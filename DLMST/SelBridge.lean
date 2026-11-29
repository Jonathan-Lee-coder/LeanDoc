import DLMST.BatchSel
import DLMST.SelRec
import DLMST.BatchComp

/-!
# 第 305 批：选择对象合一——§3.2 的逐顶点选择就是抽象选择过程

`BatchSel.lean` 里驱动器的辐条由 `selAt`（把该顶点入射代表排序后截前 `k` 个）给出，
第 290–304 批的语义与代价则关于抽象过程 `selAnswer`／`selRec`（按名次取前 `k` 个代表）。
本批把两套定义**机检合一**：

* `repsAt_eq_repsOf`：逐顶点代表集就是抽象代表集，组函数取「另一端」。
* `selAt_eq_selAnswer`：排序截断 = 名次 `< k` 的代表（核心引理，纯列表事实）。
* `mem_selAt_iff`：成员的两种说法。
* `selAt_eq_selRec`：`selAt` 就是 `selRec` 在真实顶点实例上的输出（燃料 `|Bv|`）——
  于是第 292–304 批的计数是**真实顶点上的选择过程**的计数。
* `card_Bv_le_degIn`、`sum_card_Bv_le`：`|Bv| ≤ degIn`、`Σ_v |Bv| ≤ 2|B|`，把逐顶点
  规模接到 §3.2 的握手计数上（环按两次计，故是 `≤`）。

**边界**：`selAt` 的实现是整表 `List.sort`，排序比较数未计账；有代价的是 `selRec` 过程
（第 292 批）。本批给的是「过程输出 = 声明集合」这一语义桥，不是可执行实现（B1 其余）。
-/

namespace DLMST
open Classical

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : WGraph V E} [LinearOrder E]

/-- 逐顶点代表集 = 抽象代表集（组函数「另一端」）。 -/
theorem repsAt_eq_repsOf (B : Finset E) (adm : E → Prop) (v : V) :
    repsAt G B adm v = repsOf (other G v) adm (Bv G v B) := rfl

/-- **排序截断 = 名次前 `k`**：`selAt` 与 `selAnswer` 是同一个集合。 -/
theorem selAt_eq_selAnswer (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V) :
    selAt G B adm k v = selAnswer (other G v) adm (Bv G v B) k := by
  ext e
  rw [mem_selAt, mem_answer]
  set l := sortReps G B adm v with hl
  have hnodup : l.Nodup := by rw [hl]; exact sortReps_nodup
  have hpair : l.Pairwise (fun a b => a < b) := by rw [hl]; exact sortReps_pairwise
  have hmem : ∀ f, f ∈ l ↔ f ∈ repsAt G B adm v := by
    intro f; rw [hl]; exact mem_sortReps
  have hrank : rank (other G v) adm (Bv G v B) e
      = ((repsAt G B adm v).filter fun f => f < e).card := by
    unfold rank
    rw [← repsAt_eq_repsOf]
  rw [hrank]
  constructor
  · intro he
    have hel : e ∈ l := List.mem_of_mem_take he
    have heR : e ∈ repsAt G B adm v := (hmem e).mp hel
    refine ⟨(mem_repsAt.mp heR).2, ?_⟩
    obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hel
    have hjk : j < k := by
      obtain ⟨i', hi', hgeti'⟩ := List.getElem_of_mem he
      have hi'k : i' < k := by
        rw [List.length_take] at hi'
        exact lt_of_lt_of_le hi' (Nat.min_le_left _ _)
      have hi'len : i' < l.length := by
        rw [List.length_take] at hi'
        exact lt_of_lt_of_le hi' (Nat.min_le_right _ _)
      have heq : l[i'] = l[j] := by
        have h1 : (l.take k)[i'] = l[i'] := List.getElem_take
        rw [h1] at hgeti'
        exact hgeti'.trans hgetj.symm
      have hinj := (List.Nodup.getElem_inj hnodup).mp heq
      omega
    have hsub : (repsAt G B adm v).filter (fun f => f < e) ⊆ (l.take j).toFinset := by
      intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨hfR, hfe⟩ := hf
      have hfl : f ∈ l := (hmem f).mpr hfR
      obtain ⟨i, hi, hgeti⟩ := List.getElem_of_mem hfl
      have hij : i < j := by
        by_contra hge
        rw [Nat.not_lt] at hge
        rcases lt_or_eq_of_le hge with hlt | heq
        · have hp := hpair.rel_get_of_lt (show (⟨j, hj⟩ : Fin l.length) < ⟨i, hi⟩ from hlt)
          have hgj : l.get ⟨j, hj⟩ = e := hgetj
          have hgi : l.get ⟨i, hi⟩ = f := hgeti
          rw [hgj, hgi] at hp
          exact absurd hp (not_lt.mpr hfe.le)
        · subst heq
          rw [hgetj] at hgeti
          exact absurd hgeti.symm (ne_of_lt hfe)
      have hmemtake : f ∈ l.take j := by
        have hi_tj : i < (l.take j).length := by
          rw [List.length_take]
          exact lt_min hij hi
        have h1 : (l.take j)[i] = f := by
          rw [List.getElem_take]
          exact hgeti
        exact List.mem_of_getElem h1
      exact List.mem_toFinset.mpr hmemtake
    have hcard := Finset.card_le_card hsub
    have hcard2 : (l.take j).toFinset.card ≤ j := by
      have h := List.toFinset_card_le (l.take j)
      rw [List.length_take] at h
      exact le_trans h (Nat.min_le_left _ _)
    omega
  · intro he
    obtain ⟨his, hrk⟩ := he
    have heR : e ∈ repsAt G B adm v := mem_repsAt.mpr ⟨his.1, his⟩
    have hel : e ∈ l := (hmem e).mpr heR
    have hcardlt : ((repsAt G B adm v).filter fun f => f < e).card < k := by
      rw [← hrank]
      exact hrk
    obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hel
    have hjk : j < k := by
      by_contra hge
      rw [Nat.not_lt] at hge
      have hsub : (l.take k).toFinset ⊆ (repsAt G B adm v).filter (fun f => f < e) := by
        intro f hf
        have hftake : f ∈ l.take k := List.mem_toFinset.mp hf
        obtain ⟨i, hi, hgeti⟩ := List.getElem_of_mem hftake
        have hilen : i < l.length := by
          rw [List.length_take] at hi
          exact lt_of_lt_of_le hi (Nat.min_le_right _ _)
        have hik : i < k := by
          rw [List.length_take] at hi
          exact lt_of_lt_of_le hi (Nat.min_le_left _ _)
        have h1 : l[i] = f := by
          rw [List.getElem_take] at hgeti
          exact hgeti
        have hij : i < j := lt_of_lt_of_le hik hge
        have hp := hpair.rel_get_of_lt (show (⟨i, hilen⟩ : Fin l.length) < ⟨j, hj⟩ from hij)
        have hgi : l.get ⟨i, hilen⟩ = f := h1
        have hgj : l.get ⟨j, hj⟩ = e := hgetj
        rw [hgi, hgj] at hp
        rw [Finset.mem_filter]
        exact ⟨(hmem f).mp (List.mem_of_mem_take hftake), hp⟩
      have hklen : k ≤ l.length := le_trans hge (le_of_lt hj)
      have hnodupt : (l.take k).Nodup :=
        List.Sublist.nodup (List.take_sublist k l) hnodup
      have hcardk : (l.take k).toFinset.card = k := by
        rw [List.toFinset_card_of_nodup hnodupt, List.length_take, Nat.min_eq_left hklen]
      have hle := Finset.card_le_card hsub
      omega
    have hmemtake : e ∈ l.take k := by
      have hj_tk : j < (l.take k).length := by
        rw [List.length_take]
        exact lt_min hjk hj
      have h1 : (l.take k)[j] = e := by
        rw [List.getElem_take]
        exact hgetj
      exact List.mem_of_getElem h1
    exact hmemtake

/-- 成员的两种说法：`selAt` 的成员就是「代表且名次 `< k`」。 -/
theorem mem_selAt_iff (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V) {e : E} :
    e ∈ selAt G B adm k v ↔
      IsRep (other G v) adm (Bv G v B) e ∧ rank (other G v) adm (Bv G v B) e < k := by
  rw [selAt_eq_selAnswer, mem_answer]

/-- **`selAt` 是选择过程的输出**：燃料取 `|Bv|` 的 `selRec` 恰好给出驱动器声明的辐条集。 -/
theorem selAt_eq_selRec (B : Finset E) (adm : E → Prop) (k : ℕ) (v : V) :
    selAt G B adm k v =
      selRec (other G v) adm (Bv G v B).card (Bv G v B) k := by
  rw [selRec_card, selAt_eq_selAnswer]

/-- `Bv` 的规模不超过 §3.2 的度（src 纤维 ＋ dst 纤维；环计两次故是 `≤`）。 -/
theorem card_Bv_le_degIn (B : Finset E) (v : V) :
    (Bv G v B).card ≤ degIn G.src G.dst B v := by
  classical
  have h1 : Bv G v B = (B.filter fun e => G.src e = v) ∪ (B.filter fun e => G.dst e = v) := by
    ext e
    rw [mem_Bv, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [incident]
    tauto
  rw [h1]
  exact Finset.card_union_le _ _

/-- **握手**：`Σ_v |Bv| ≤ 2|B|`（环按两次计）。 -/
theorem sum_card_Bv_le (B : Finset E) :
    (∑ v : V, (Bv G v B).card) ≤ 2 * B.card := by
  classical
  have h1 : (∑ v : V, (Bv G v B).card) ≤ ∑ v : V, degIn G.src G.dst B v :=
    Finset.sum_le_sum fun v _ => card_Bv_le_degIn (G := G) B v
  have h2 : (∑ v : V, degIn G.src G.dst B v) = 2 * B.card := sum_degIn G.src G.dst B
  rw [h2] at h1
  exact h1

end DLMST