import DLMST.DriverLiteDerived
import DLMST.LSSRun
import DLMST.FinalCharge
import DLMST.KruskalSpan
import DLMST.MergeRoot
import DLMST.MassRoots

/-!
# 第四百三十二批：驱动↔并查集桥（ScanUF；自建实现层，非论文方法）

§3 的驱动 `DriverLite` 是**声明式**的：`F = preF sc (t²)`，而 `step` 的接受判定走
`Classical` 的 `Conn`。第 390–431 批的 (ii) 记账则完全活在**可执行**的双层并查集
`LSS`／`LTrace` 上（按大小合并＋全链压缩）。两层此前**互不相连**（`Section36`／`DriverLite`
里没有一处 `LSS`）。本批把桥架起来：

* **④ `MassInv` 由构造给出**：`initLSS`（恒等森林、规模全 1）三不变量全部机检
  （`orbitId_acyclic`／`sizeInv_id`／`massInv_id`），而 `LSS.link` 已由
  `MassInv_linkP`（第 398 批）与 `sizeLink_linkP_sizeInv`（第 385 批）承接。于是
  `RankCount` 里那条「`MassInv` 作为显式语义假设」的注记**在本批的扫描对象上被消去**：
  运行从 `initLSS` 出发，`MassInv` 是定理而非假设。
* **① 扫描语义桥**：`ScanSpec L F` ＝「`Conn G F u v ↔ rootO L.f u = rootO L.f v`」。
  * `rootO_linkP_eq_iff`：合并一刀之后，根相等 ⟺ 原根相等或两个交叉配对；
  * `spec_of_link`：`insert e F`-连通性 ⟺ 合并后根相等（用第 110 批的
    `conn_insert_sep_conn` 做正向分解，反向拼 `Conn.trans` 路径）；
  * `scanStep_spec`／`scanRun_spec`：**逐步归纳**，`scanRun`（先查两端再按大小合并）
    保持 `ScanSpec`，终点是 `K G es ∅`——即 Kruskal 的接受集。
  * `DriverLite.scan_spec`：把 `R.roundData.F = preF R.sc (t²) = K G R.flat ∅`
    （`roundData_F`＋`preF_eq_K_flat`）代入，得到**驱动端口集**的根刻画。
* **代价（实测记账，非 RAM）**：`scanTrace` 把每步的 `LTrace` 接起来；
  `scanTrace_budget`＝`cost + 末预算 ≤ 4|es| + 初预算`（每边两次查找＋至多一次合并），
  `scanTrace_cost_le`＝`cost ≤ 4|es| + |V|·log₂|V|`，以及第 431 批的
  `log*` 形与两者的取小。对驱动实例：`|flat| = |E₀|`（`flat_nodup`＋
  `flat_toFinset`，槽位分类互不相交），于是**每份调用的扫描代价 `≤ 4|E₀| + |V|·log₂|V|`**。

**边界（诚实）**：这是**单位代价的计数模型**（每次根测试、每次写指针计 1），不是机器级
RAM 计时；②（整条算法的 RAM 账）在下一批把本批的每实例账单沿 `Level.chain` 求和。
③（Tarjan `O(m α)`）与本批无关，仍为可选收紧；⑥（B4 的有限均匀层）不依赖未证命题，
不在此批。事实来源与模型—论文对应仍按人类审阅口径，结论仍为 **可信，未确认**。

机检结果：`lake env lean` 通过，无 `sorry`。
-/

namespace DLMST

namespace Session

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : WGraph V E}

/-! ## 0. 初始态：`MassInv` 与 `SizeInv` 由构造给出（④） -/

/-- 恒等映射的轨道原地不动。 -/
theorem orbit_id (k : ℕ) (x : V) : orbit (id : V → V) k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit_succ]; exact ih

/-- 恒等映射无环。 -/
theorem orbitId_acyclic : OrbitAcyclic (id : V → V) := by
  intro x k _ _
  rfl

/-- 恒等森林＋规模全 1 满足 `SizeInv`。 -/
theorem sizeInv_id : SizeInv (id : V → V) (fun _ => 1) where
  pos _ := le_rfl
  card_le v _ := Fintype.card_pos_iff.mpr ⟨v⟩
  doub v hv := absurd rfl hv

/-- 恒等映射下 `v` 的子树就是 `{v}`。 -/
theorem desc_id (v : V) : desc (id : V → V) v = {v} := by
  ext w
  rw [mem_desc]
  constructor
  · rintro ⟨k, hk⟩
    rw [orbit_id] at hk
    exact Finset.mem_singleton.mpr hk
  · intro hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact ⟨0, rfl⟩

/-- 恒等森林＋规模全 1 满足 `MassInv`。 -/
theorem massInv_id : MassInv (id : V → V) (fun _ => 1) := by
  intro v
  rw [desc_id, Finset.card_singleton]

/-- **初始双层态**：每个顶点自成一棵树（规模 1），快捷层也是恒等。 -/
noncomputable def initLSS : LSS V where
  f := id
  acf := orbitId_acyclic
  sz := fun _ => 1
  sinv := sizeInv_id
  mass := massInv_id
  p := id
  hsc := Shortcut.of_eq rfl

/-- 初始态的根就是自身。 -/
theorem initLSS_rootO (x : V) :
    rootO (initLSS (V := V)).f (initLSS (V := V)).acf x = x :=
  rootO_of_fix orbitId_acyclic rfl

/-- `∅`-连通就是相等。 -/
theorem conn_empty (G : WGraph V E) {u v : V} :
    Conn G (∅ : Finset E) u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | step e he => exact absurd he (Finset.notMem_empty e)
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl
    exact Conn.refl u

/-! ## 1. 合并一刀的连接语义 -/

/-- **合并后的根相等分解**：`linkP p a b` 下两个根相等，当且仅当原根相等，或原根是两个
交叉配对 `(b, a)`／`(a, b)`。 -/
theorem rootO_linkP_eq_iff {p : V → V} (hac : OrbitAcyclic p) {a b : V}
    (ha : p a = a) (hb : p b = b) (hab : a ≠ b) {u v : V} :
    rootO (linkP p a b) (linkAcyclic hac ha hab) u
        = rootO (linkP p a b) (linkAcyclic hac ha hab) v
      ↔ rootO p hac u = rootO p hac v
          ∨ (rootO p hac u = b ∧ rootO p hac v = a)
          ∨ (rootO p hac u = a ∧ rootO p hac v = b) := by
  rw [rootO_linkP hac ha hb hab u, rootO_linkP hac ha hb hab v]
  by_cases hu : rootO p hac u = b
  · rw [if_pos hu]
    by_cases hv : rootO p hac v = b
    · rw [if_pos hv]
      constructor
      · intro _; exact Or.inl (hu.trans hv.symm)
      · intro _; rfl
    · rw [if_neg hv]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨hu, h.symm⟩)
      · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
        · exact absurd (hu.symm.trans h).symm hv
        · exact h.symm
        · exact absurd h hv
  · rw [if_neg hu]
    by_cases hv : rootO p hac v = b
    · rw [if_pos hv]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨h, hv⟩)
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd (h.trans hv) hu
        · exact absurd h hu
        · exact h
    · rw [if_neg hv]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
        · exact h
        · exact absurd h hu
        · exact absurd h hv

/-! ## 2. 语义规格与一步扫描 -/

/-- **扫描规格**：`F`-连通性由冻结森林的根相等刻画。 -/
def ScanSpec (G : WGraph V E) (L : LSS V) (F : Finset E) : Prop :=
  ∀ u v : V, Conn G F u v ↔ rootO L.f L.acf u = rootO L.f L.acf v

/-- 一步扫描前的两次查找（两端各一次）。 -/
noncomputable def scanL1 (G : WGraph V E) (L : LSS V) (e : E) : LSS V :=
  L.runFind [G.src e, G.dst e]

/-- 查找之后 `src` 的根。 -/
noncomputable def scanA (G : WGraph V E) (L : LSS V) (e : E) : V :=
  rootO (scanL1 G L e).f (scanL1 G L e).acf (G.src e)

/-- 查找之后 `dst` 的根。 -/
noncomputable def scanB (G : WGraph V E) (L : LSS V) (e : E) : V :=
  rootO (scanL1 G L e).f (scanL1 G L e).acf (G.dst e)

/-- 查找只压缩快捷层，冻结森林不动——根也不动。 -/
theorem scanL1_rootO (G : WGraph V E) (L : LSS V) (e : E) (w : V) :
    rootO (scanL1 G L e).f (scanL1 G L e).acf w = rootO L.f L.acf w :=
  rootO_congr _ _ w

/-- `scanA` 就是 `src` 的原根。 -/
theorem scanA_eq (G : WGraph V E) (L : LSS V) (e : E) :
    scanA G L e = rootO L.f L.acf (G.src e) :=
  scanL1_rootO G L e (G.src e)

/-- `scanB` 就是 `dst` 的原根。 -/
theorem scanB_eq (G : WGraph V E) (L : LSS V) (e : E) :
    scanB G L e = rootO L.f L.acf (G.dst e) :=
  scanL1_rootO G L e (G.dst e)

/-- 查找不改变规格。 -/
theorem scanL1_spec (G : WGraph V E) {L : LSS V} {F : Finset E}
    (hF : ScanSpec G L F) (e : E) : ScanSpec G (scanL1 G L e) F := by
  intro u v
  rw [scanL1_rootO G L e u, scanL1_rootO G L e v]
  exact hF u v

/-- `scanA` 是冻结森林的根，因而被固定。 -/
theorem scanHa (G : WGraph V E) (L : LSS V) (e : E) :
    (scanL1 G L e).f (scanA G L e) = scanA G L e :=
  rootO_fix (scanL1 G L e).acf (G.src e)

/-- `scanB` 是冻结森林的根，因而被固定。 -/
theorem scanHb (G : WGraph V E) (L : LSS V) (e : E) :
    (scanL1 G L e).f (scanB G L e) = scanB G L e :=
  rootO_fix (scanL1 G L e).acf (G.dst e)

/-- 两个根所属子树不相交，故规模和不超顶点数。 -/
theorem mass_add_le_card {p : V → V} {sz : V → ℕ} (hmass : MassInv p sz) {a b : V}
    (ha : p a = a) (hb : p b = b) (hab : a ≠ b) :
    sz a + sz b ≤ Fintype.card V := by
  have hdisj := desc_disjoint_roots ha hb hab
  calc sz a + sz b = (desc p a).card + (desc p b).card := by rw [hmass a, hmass b]
    _ = (desc p a ∪ desc p b).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- 合并前的规模条件（按 `(a, b)` 次序）。 -/
theorem scanHcard (G : WGraph V E) (L : LSS V) (e : E)
    (h : ¬ scanA G L e = scanB G L e) :
    (scanL1 G L e).sz (scanA G L e) + (scanL1 G L e).sz (scanB G L e)
      ≤ Fintype.card V :=
  mass_add_le_card (scanL1 G L e).mass (scanHa G L e) (scanHb G L e) h

/-- 合并前的规模条件（交换次序）。 -/
theorem scanHcardSwap (G : WGraph V E) (L : LSS V) (e : E)
    (h : ¬ scanA G L e = scanB G L e) :
    (scanL1 G L e).sz (scanB G L e) + (scanL1 G L e).sz (scanA G L e)
      ≤ Fintype.card V := by
  have hm := scanHcard G L e h
  omega

/-- **合并一刀的规格**：从 `ScanSpec L F` 与「`e` 的两端尚未连通」，得到
`insert e F` 在合并态上的根刻画。 -/
theorem spec_of_link (G : WGraph V E) (L : LSS V) (F : Finset E) {a b : V}
    (hF : ScanSpec G L F) {e : E} (hsep : ¬ Conn G F (G.src e) (G.dst e))
    (ha : L.f a = a) (hb : L.f b = b) (hab : a ≠ b)
    (hassoc : (rootO L.f L.acf (G.src e) = a ∧ rootO L.f L.acf (G.dst e) = b)
      ∨ (rootO L.f L.acf (G.src e) = b ∧ rootO L.f L.acf (G.dst e) = a))
    (hle : L.sz b ≤ L.sz a) (hcard : L.sz a + L.sz b ≤ Fintype.card V) :
    ScanSpec G (L.link a b ha hb hab hle hcard) (insert e F) := by
  intro u v
  show Conn G (insert e F) u v
      ↔ rootO (linkP L.f a b) (linkAcyclic L.acf ha hab) u
        = rootO (linkP L.f a b) (linkAcyclic L.acf ha hab) v
  rw [rootO_linkP_eq_iff L.acf ha hb hab]
  constructor
  · intro hconn
    rcases conn_insert_sep_conn hsep hconn with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ((hF u v).mp h)
    · rcases hassoc with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact Or.inr (Or.inr ⟨(hF u _).mp h1 |>.trans hs,
          ((hF _ v).mp h2).symm.trans hd⟩)
      · exact Or.inr (Or.inl ⟨(hF u _).mp h1 |>.trans hs,
          ((hF _ v).mp h2).symm.trans hd⟩)
    · rcases hassoc with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact Or.inr (Or.inl ⟨(hF u _).mp h1 |>.trans hd,
          ((hF _ v).mp h2).symm.trans hs⟩)
      · exact Or.inr (Or.inr ⟨(hF u _).mp h1 |>.trans hd,
          ((hF _ v).mp h2).symm.trans hs⟩)
  · rintro (h | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Conn.mono (Finset.subset_insert e F) ((hF u v).mpr h)
    · -- `ru = b`、`rv = a`：`b` 与 `a` 分别落在 `src`/`dst` 或 `dst`/`src`
      rcases hassoc with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · have h1 : Conn G (insert e F) u (G.dst e) :=
          Conn.mono (Finset.subset_insert e F) ((hF u _).mpr (hu.trans hd.symm))
        have h2 : Conn G (insert e F) (G.src e) v :=
          Conn.mono (Finset.subset_insert e F) ((hF _ v).mpr (hs.trans hv.symm))
        exact Conn.trans (Conn.trans h1
          (Conn.symm (Conn.step e (Finset.mem_insert_self e F)))) h2
      · have h1 : Conn G (insert e F) u (G.src e) :=
          Conn.mono (Finset.subset_insert e F) ((hF u _).mpr (hu.trans hs.symm))
        have h2 : Conn G (insert e F) (G.dst e) v :=
          Conn.mono (Finset.subset_insert e F) ((hF _ v).mpr (hd.trans hv.symm))
        exact Conn.trans (Conn.trans h1 (Conn.step e (Finset.mem_insert_self e F))) h2
    · -- `ru = a`、`rv = b`：走 `u → src → dst → v`（或 `u → dst → src → v`）
      rcases hassoc with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · have h1 : Conn G (insert e F) u (G.src e) :=
          Conn.mono (Finset.subset_insert e F) ((hF u _).mpr (hu.trans hs.symm))
        have h2 : Conn G (insert e F) (G.dst e) v :=
          Conn.mono (Finset.subset_insert e F) ((hF _ v).mpr (hd.trans hv.symm))
        exact Conn.trans (Conn.trans h1 (Conn.step e (Finset.mem_insert_self e F))) h2
      · have h1 : Conn G (insert e F) u (G.dst e) :=
          Conn.mono (Finset.subset_insert e F) ((hF u _).mpr (hu.trans hd.symm))
        have h2 : Conn G (insert e F) (G.src e) v :=
          Conn.mono (Finset.subset_insert e F) ((hF _ v).mpr (hs.trans hv.symm))
        exact Conn.trans (Conn.trans h1
          (Conn.symm (Conn.step e (Finset.mem_insert_self e F)))) h2

/-- **一步扫描的轨迹**：两次查找＋（若两端不同根）一次按大小合并。 -/
noncomputable def scanStepT (G : WGraph V E) (L : LSS V) (e : E) :
    Σ L' : LSS V, LTrace L L' :=
  if h : scanA G L e = scanB G L e then
    ⟨scanL1 G L e, LTrace.finds L [G.src e, G.dst e] (LTrace.nil _)⟩
  else
    if hle : (scanL1 G L e).sz (scanB G L e) ≤ (scanL1 G L e).sz (scanA G L e) then
      ⟨(scanL1 G L e).link (scanA G L e) (scanB G L e) (scanHa G L e) (scanHb G L e)
          h hle (scanHcard G L e h),
        LTrace.finds L [G.src e, G.dst e]
          (LTrace.links (scanL1 G L e) (scanA G L e) (scanB G L e)
            (scanHa G L e) (scanHb G L e) h hle (scanHcard G L e h) (LTrace.nil _))⟩
    else
      ⟨(scanL1 G L e).link (scanB G L e) (scanA G L e) (scanHb G L e) (scanHa G L e)
          (Ne.symm h) (Nat.le_of_not_le hle) (scanHcardSwap G L e h),
        LTrace.finds L [G.src e, G.dst e]
          (LTrace.links (scanL1 G L e) (scanB G L e) (scanA G L e)
            (scanHb G L e) (scanHa G L e) (Ne.symm h) (Nat.le_of_not_le hle)
            (scanHcardSwap G L e h) (LTrace.nil _))⟩

/-- 一步扫描的状态（轨迹的终点）。 -/
noncomputable def scanStep (G : WGraph V E) (L : LSS V) (e : E) : LSS V :=
  (scanStepT G L e).1

/-- 轨迹终点就是 `scanStep`。 -/
theorem scanStepT_fst (G : WGraph V E) (L : LSS V) (e : E) :
    (scanStepT G L e).1 = scanStep G L e := rfl

/-- **一步扫描保持规格**：`ScanSpec L F → ScanSpec (scanStep L e) (step G F e)`。 -/
theorem scanStep_spec (G : WGraph V E) (L : LSS V) (F : Finset E) (e : E)
    (hF : ScanSpec G L F) : ScanSpec G (scanStep G L e) (step G F e) := by
  have h1 := scanL1_spec G hF e
  have hconn := h1 (G.src e) (G.dst e)
  show ScanSpec G (scanStepT G L e).1 (step G F e)
  unfold scanStepT
  by_cases hc : scanA G L e = scanB G L e
  · rw [dif_pos hc]
    show ScanSpec G (scanL1 G L e) (step G F e)
    rw [step_reject G F e (hconn.mpr hc)]
    exact h1
  · have hsep : ¬ Conn G F (G.src e) (G.dst e) := fun hcon => hc (hconn.mp hcon)
    rw [dif_neg hc]
    rw [step_accept G F e hsep]
    by_cases hle : (scanL1 G L e).sz (scanB G L e) ≤ (scanL1 G L e).sz (scanA G L e)
    · rw [dif_pos hle]
      show ScanSpec G
        ((scanL1 G L e).link (scanA G L e) (scanB G L e) (scanHa G L e) (scanHb G L e)
          hc hle (scanHcard G L e hc)) (insert e F)
      exact spec_of_link G (scanL1 G L e) F h1 hsep (scanHa G L e) (scanHb G L e) hc
        (Or.inl ⟨rfl, rfl⟩) hle (scanHcard G L e hc)
    · rw [dif_neg hle]
      show ScanSpec G
        ((scanL1 G L e).link (scanB G L e) (scanA G L e) (scanHb G L e) (scanHa G L e)
          (Ne.symm hc) (Nat.le_of_not_le hle) (scanHcardSwap G L e hc)) (insert e F)
      exact spec_of_link G (scanL1 G L e) F h1 hsep (scanHb G L e) (scanHa G L e)
        (Ne.symm hc) (Or.inr ⟨rfl, rfl⟩) (Nat.le_of_not_le hle)
        (scanHcardSwap G L e hc)

/-- 按序扫描一串边。 -/
noncomputable def scanRun (G : WGraph V E) (L : LSS V) : List E → LSS V
  | [] => L
  | e :: es => scanRun G (scanStep G L e) es

/-- **整串扫描保持规格**：终点态在 `K G es F` 上满足规格。 -/
theorem scanRun_spec (G : WGraph V E) (L : LSS V) (es : List E) (F : Finset E)
    (hF : ScanSpec G L F) : ScanSpec G (scanRun G L es) (K G es F) := by
  induction es generalizing L F with
  | nil => simpa [scanRun, K_nil] using hF
  | cons e es ih =>
    rw [scanRun, K_cons]
    exact ih (scanStep G L e) (step G F e) (scanStep_spec G L F e hF)

/-- 空扫描从初始态出发满足空集规格。 -/
theorem init_spec (G : WGraph V E) : ScanSpec G (initLSS (V := V)) (∅ : Finset E) := by
  intro u v
  rw [conn_empty G, initLSS_rootO, initLSS_rootO]

/-! ## 3. 轨迹计数 -/

open Classical in
/-- 轨迹接连：先 `t₁` 后 `t₂`。 -/
noncomputable def LTrace.trans {L L' L'' : LSS V} (t₁ : LTrace L L') (t₂ : LTrace L' L'') :
    LTrace L L'' :=
  match t₁ with
  | .nil _ => t₂
  | .finds L l rest => .finds L l (rest.trans t₂)
  | .links L a b ha hb hab hle hcard rest => .links L a b ha hb hab hle hcard (rest.trans t₂)

/-- 接连的代价相加。 -/
theorem LTrace.trans_cost {L L' L'' : LSS V} (t₁ : LTrace L L') (t₂ : LTrace L' L'') :
    (t₁.trans t₂).cost = t₁.cost + t₂.cost := by
  induction t₁ with
  | nil L => show t₂.cost = 0 + t₂.cost; omega
  | finds L l rest ih =>
    show L.costRun l + (rest.trans t₂).cost = (L.costRun l + rest.cost) + t₂.cost
    rw [ih]; omega
  | links L a b ha hb hab hle hcard rest ih =>
    show 1 + (rest.trans t₂).cost = (1 + rest.cost) + t₂.cost
    rw [ih]; omega

/-- 接连的配额相加。 -/
theorem LTrace.trans_len {L L' L'' : LSS V} (t₁ : LTrace L L') (t₂ : LTrace L' L'') :
    (t₁.trans t₂).len = t₁.len + t₂.len := by
  induction t₁ with
  | nil L => show t₂.len = 0 + t₂.len; omega
  | finds L l rest ih =>
    show l.length + (rest.trans t₂).len = (l.length + rest.len) + t₂.len
    rw [ih]; omega
  | links L a b ha hb hab hle hcard rest ih =>
    show 1 + (rest.trans t₂).len = (1 + rest.len) + t₂.len
    rw [ih]; omega

/-- **一步的预算账**：至多 4 个配额（两次查找）＋至多 1 个（合并）。 -/
theorem scanStepT_budget (G : WGraph V E) (L : LSS V) (e : E) :
    (scanStepT G L e).2.cost +
        rankBudget (scanStepT G L e).1.toPSS.p (scanStepT G L e).1.toPSS.sz
      ≤ 4 + rankBudget L.toPSS.p L.toPSS.sz := by
  unfold scanStepT
  by_cases hc : scanA G L e = scanB G L e
  · rw [dif_pos hc]
    show L.costRun [G.src e, G.dst e]
        + rankBudget (scanL1 G L e).toPSS.p (scanL1 G L e).toPSS.sz
      ≤ 4 + rankBudget L.toPSS.p L.toPSS.sz
    have h1 : L.costRun [G.src e, G.dst e]
        + rankBudget (scanL1 G L e).toPSS.p (scanL1 G L e).toPSS.sz
        ≤ 4 + rankBudget L.toPSS.p L.toPSS.sz := by
      simpa [scanL1] using LSS.runFind_budget L [G.src e, G.dst e]
    exact h1
  · rw [dif_neg hc]
    by_cases hle : (scanL1 G L e).sz (scanB G L e) ≤ (scanL1 G L e).sz (scanA G L e)
    · rw [dif_pos hle]
      show L.costRun [G.src e, G.dst e] + 1
          + rankBudget
              ((scanL1 G L e).link (scanA G L e) (scanB G L e) (scanHa G L e) (scanHb G L e)
                hc hle (scanHcard G L e hc)).toPSS.p
              ((scanL1 G L e).link (scanA G L e) (scanB G L e) (scanHa G L e) (scanHb G L e)
                hc hle (scanHcard G L e hc)).toPSS.sz
        ≤ 4 + rankBudget L.toPSS.p L.toPSS.sz
      have h1 : L.costRun [G.src e, G.dst e]
          + rankBudget (scanL1 G L e).toPSS.p (scanL1 G L e).toPSS.sz
          ≤ 4 + rankBudget L.toPSS.p L.toPSS.sz := by
        simpa [scanL1] using LSS.runFind_budget L [G.src e, G.dst e]
      have h2 := LSS.link_budget (scanL1 G L e) (scanA G L e) (scanB G L e)
        (scanHa G L e) (scanHb G L e) hc hle (scanHcard G L e hc)
      omega
    · rw [dif_neg hle]
      show L.costRun [G.src e, G.dst e] + 1
          + rankBudget
              ((scanL1 G L e).link (scanB G L e) (scanA G L e) (scanHb G L e) (scanHa G L e)
                (Ne.symm hc) (Nat.le_of_not_le hle) (scanHcardSwap G L e hc)).toPSS.p
              ((scanL1 G L e).link (scanB G L e) (scanA G L e) (scanHb G L e) (scanHa G L e)
                (Ne.symm hc) (Nat.le_of_not_le hle) (scanHcardSwap G L e hc)).toPSS.sz
        ≤ 4 + rankBudget L.toPSS.p L.toPSS.sz
      have h1 : L.costRun [G.src e, G.dst e]
          + rankBudget (scanL1 G L e).toPSS.p (scanL1 G L e).toPSS.sz
          ≤ 4 + rankBudget L.toPSS.p L.toPSS.sz := by
        simpa [scanL1] using LSS.runFind_budget L [G.src e, G.dst e]
      have h2 := LSS.link_budget (scanL1 G L e) (scanB G L e) (scanA G L e)
        (scanHb G L e) (scanHa G L e) (Ne.symm hc) (Nat.le_of_not_le hle)
        (scanHcardSwap G L e hc)
      omega

/-- 一步的配额至多 3。 -/
theorem scanStepT_len (G : WGraph V E) (L : LSS V) (e : E) :
    (scanStepT G L e).2.len ≤ 3 := by
  unfold scanStepT
  by_cases hc : scanA G L e = scanB G L e
  · rw [dif_pos hc]; simp [LTrace.len]
  · rw [dif_neg hc]
    by_cases hle : (scanL1 G L e).sz (scanB G L e) ≤ (scanL1 G L e).sz (scanA G L e)
    · rw [dif_pos hle]; simp [LTrace.len]
    · rw [dif_neg hle]; simp [LTrace.len]

/-- 整串扫描的轨迹。 -/
noncomputable def scanTrace (G : WGraph V E) (L : LSS V) :
    (es : List E) → Σ L' : LSS V, LTrace L L'
  | [] => ⟨L, LTrace.nil L⟩
  | e :: es =>
    ⟨(scanTrace G (scanStepT G L e).1 es).1,
      LTrace.trans (scanStepT G L e).2 (scanTrace G (scanStepT G L e).1 es).2⟩

/-- 轨迹终点就是 `scanRun`。 -/
theorem scanTrace_fst (G : WGraph V E) (L : LSS V) (es : List E) :
    (scanTrace G L es).1 = scanRun G L es := by
  induction es generalizing L with
  | nil => rfl
  | cons e es ih =>
    show (scanTrace G (scanStepT G L e).1 es).1 = scanRun G (scanStep G L e) es
    rw [ih (scanStepT G L e).1, scanStepT_fst]

/-- **整串预算账**：`cost + 末预算 ≤ 4|es| + 初预算`。 -/
theorem scanTrace_budget (G : WGraph V E) (L : LSS V) (es : List E) :
    (scanTrace G L es).2.cost +
        rankBudget (scanTrace G L es).1.toPSS.p (scanTrace G L es).1.toPSS.sz
      ≤ 4 * es.length + rankBudget L.toPSS.p L.toPSS.sz := by
  induction es generalizing L with
  | nil => simp [scanTrace, LTrace.cost]
  | cons e es ih =>
    show (LTrace.trans (scanStepT G L e).2 (scanTrace G (scanStepT G L e).1 es).2).cost
        + rankBudget (scanTrace G (scanStepT G L e).1 es).1.toPSS.p
            (scanTrace G (scanStepT G L e).1 es).1.toPSS.sz
      ≤ 4 * (e :: es).length + rankBudget L.toPSS.p L.toPSS.sz
    rw [LTrace.trans_cost, List.length_cons]
    have h1 := scanStepT_budget G L e
    have h2 := ih (scanStepT G L e).1
    omega

/-- **整串实测代价**：`cost ≤ 4|es| + |V|·log₂|V|`。 -/
theorem scanTrace_cost_le (G : WGraph V E) (L : LSS V) (es : List E) :
    (scanTrace G L es).2.cost
      ≤ 4 * es.length + Fintype.card V * Nat.log2 (Fintype.card V) := by
  have h := scanTrace_budget G L es
  have hcap := rankUsed_le_card L.toPSS.inv L.toPSS.ac
  unfold rankBudget at h
  omega

/-- 整串配额至多 `3|es|`。 -/
theorem scanTrace_len_le (G : WGraph V E) (L : LSS V) (es : List E) :
    (scanTrace G L es).2.len ≤ 3 * es.length := by
  induction es generalizing L with
  | nil => simp [scanTrace, LTrace.len]
  | cons e es ih =>
    show (LTrace.trans (scanStepT G L e).2 (scanTrace G (scanStepT G L e).1 es).2).len
      ≤ 3 * (e :: es).length
    rw [LTrace.trans_len, List.length_cons]
    have h1 := scanStepT_len G L e
    have h2 := ih (scanStepT G L e).1
    omega

/-- **整串代价的 `log*` 形**（第 431 批的轨迹界＋本批的配额界）。 -/
theorem scanTrace_cost_le_logStar (G : WGraph V E) (L : LSS V) (es : List E) :
    (scanTrace G L es).2.cost
      ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
        + 3 * es.length * (2 * lgStar (Fintype.card V) + 3) := by
  have h := LTrace.cost_le_logStar (scanTrace G L es).2
  have hl := scanTrace_len_le G L es
  have hmul : (scanTrace G L es).2.len * (2 * lgStar (Fintype.card V) + 3)
      ≤ 3 * es.length * (2 * lgStar (Fintype.card V) + 3) :=
    Nat.mul_le_mul_right _ hl
  omega

end Session

/-! ## 4. 驱动实例：`flat` 的槽位分类与账单 -/

open Session

namespace DriverLite

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]
  {G : WGraph V E} {P : Finset V} {E₀ : Finset E} {t : ℕ}

/-- 该调用一轮轮扫下来的边表（`t²` 个槽位依次拼接）。 -/
noncomputable def flat (R : DriverLite G P E₀ t) : List E :=
  (List.range (t ^ 2)).flatMap R.sc

/-- 单个槽位的扫描表无重复。 -/
theorem scanOfSlot_nodup (slot : E → Fin (t ^ 2)) (P : Finset V) (E₀ : Finset E) (k : ℕ) :
    (scanOfSlot slot P E₀ k).Nodup := by
  unfold scanOfSlot
  split
  · exact Finset.sort_nodup _ _
  · exact List.nodup_nil

/-- **`flat` 无重复**：不同槽位扫到的边集互不相交（槽位分类是函数）。 -/
theorem flat_nodup (R : DriverLite G P E₀ t) : R.flat.Nodup := by
  rw [flat, List.nodup_flatMap]
  constructor
  · intro k _
    exact scanOfSlot_nodup R.slot P E₀ k
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [Function.onFun, List.disjoint_left]
    intro a ha hb
    rw [show (List.range (t ^ 2))[i] = i from List.getElem_range hi] at ha
    rw [show (List.range (t ^ 2))[j] = j from List.getElem_range hj] at hb
    obtain ⟨h1, e1⟩ := scanOfSlot_slot R.slot P E₀ i ha
    obtain ⟨h2, e2⟩ := scanOfSlot_slot R.slot P E₀ j hb
    have hfin : (⟨i, h1⟩ : Fin (t ^ 2)) = ⟨j, h2⟩ := e1.symm.trans e2
    exact absurd (by simpa using congrArg Fin.val hfin) (Nat.ne_of_lt hij)

/-- `flat` 去重后恰好是实例边集。 -/
theorem flat_toFinset (R : DriverLite G P E₀ t) : R.flat.toFinset = E₀ := by
  ext e
  rw [List.mem_toFinset]
  constructor
  · intro he
    rw [flat, List.mem_flatMap] at he
    obtain ⟨k, _, hek⟩ := he
    exact scanOfSlot_sub R.slot P E₀ k hek
  · intro he
    rw [flat, List.mem_flatMap]
    obtain ⟨k, hk, hmem⟩ := scanOfSlot_cover R.slot P E₀ he
    exact ⟨k, List.mem_range.mpr hk, hmem⟩

/-- **`|flat| = |E₀|`**。 -/
theorem flat_length (R : DriverLite G P E₀ t) : R.flat.length = E₀.card := by
  rw [← List.toFinset_card_of_nodup R.flat_nodup, R.flat_toFinset]

/-- **驱动端口集的根刻画**：可执行扫描的终态 `f`-根相等 ⟺ `R.roundData.F`-连通。 -/
theorem scan_spec (R : DriverLite G P E₀ t) :
    ScanSpec G (scanRun G (initLSS (V := V)) R.flat) R.roundData.F := by
  rw [R.roundData_F, preF_eq_K_flat]
  show ScanSpec G (scanRun G (initLSS (V := V)) R.flat) (K G R.flat ∅)
  exact scanRun_spec G _ R.flat ∅ (init_spec G)

/-- 轨迹终态上的同一规格。 -/
theorem scanTrace_spec (R : DriverLite G P E₀ t) :
    ScanSpec G (scanTrace G (initLSS (V := V)) R.flat).1 R.roundData.F := by
  rw [scanTrace_fst]
  exact R.scan_spec

/-- **每份调用的扫描代价（实测计数）**：`≤ 4|E₀| + |V|·log₂|V|`。 -/
theorem scan_cost_le (R : DriverLite G P E₀ t) :
    (scanTrace G (initLSS (V := V)) R.flat).2.cost
      ≤ 4 * E₀.card + Fintype.card V * Nat.log2 (Fintype.card V) := by
  have h := scanTrace_cost_le G (initLSS (V := V)) R.flat
  rwa [R.flat_length] at h

/-- **每份调用的扫描代价（`log*` 形）**。 -/
theorem scan_cost_le_logStar (R : DriverLite G P E₀ t) :
    (scanTrace G (initLSS (V := V)) R.flat).2.cost
      ≤ 4 * Fintype.card V * (lgStar (Fintype.card V) + 1)
        + 3 * E₀.card * (2 * lgStar (Fintype.card V) + 3) := by
  have h := scanTrace_cost_le_logStar G (initLSS (V := V)) R.flat
  rwa [R.flat_length] at h

end DriverLite

/-! ## 5. 非空实例：三顶点路径图上的真实扫描 -/

namespace ScanUFDemo

/-- 三顶点、两条边的路径图 `0 —0— 1 —1— 2`。 -/
def Gpath3 : WGraph (Fin 3) (Fin 2) where
  endpoints e := if e = 0 then (0, 1) else (1, 2)
  weight _ := 0

theorem Gpath3_src0 : Gpath3.src (0 : Fin 2) = 0 := by
  simp [Gpath3, WGraph.src]

theorem Gpath3_dst0 : Gpath3.dst (0 : Fin 2) = 1 := by
  simp [Gpath3, WGraph.dst]

theorem Gpath3_src1 : Gpath3.src (1 : Fin 2) = 1 := by
  simp [Gpath3, WGraph.src, show (1 : Fin 2) ≠ 0 from by decide]

theorem Gpath3_dst1 : Gpath3.dst (1 : Fin 2) = 2 := by
  simp [Gpath3, WGraph.dst, show (1 : Fin 2) ≠ 0 from by decide]

/-- 扫描后 `0` 与 `2` 被连通（两条边都被接受）。 -/
theorem path3_conn : Conn Gpath3 (K Gpath3 [(0 : Fin 2), 1] ∅) 0 2 := by
  have h0 := K_conn_of_mem (G := Gpath3) (l := [(0 : Fin 2), 1]) (e := 0)
    (by rw [List.mem_toFinset]; simp)
  have h1 := K_conn_of_mem (G := Gpath3) (l := [(0 : Fin 2), 1]) (e := 1)
    (by rw [List.mem_toFinset]; simp)
  rw [Gpath3_src0, Gpath3_dst0] at h0
  rw [Gpath3_src1, Gpath3_dst1] at h1
  exact Conn.trans h0 h1

/-- **读回**：可执行扫描的终态把 `0`、`2` 放进同一个 `f`-根——桥在真实图上闭合。 -/
theorem demo_root :
    rootO (Session.scanRun Gpath3 (Session.initLSS (V := Fin 3)) [(0 : Fin 2), 1]).f
        (Session.scanRun Gpath3 (Session.initLSS (V := Fin 3)) [(0 : Fin 2), 1]).acf 0
      = rootO (Session.scanRun Gpath3 (Session.initLSS (V := Fin 3)) [(0 : Fin 2), 1]).f
          (Session.scanRun Gpath3 (Session.initLSS (V := Fin 3)) [(0 : Fin 2), 1]).acf 2 := by
  have hspec := Session.scanRun_spec Gpath3 (Session.initLSS (V := Fin 3))
    [(0 : Fin 2), 1] ∅ (Session.init_spec Gpath3)
  exact (hspec 0 2).mp path3_conn

/-- 实例上的代价界（`≤ 8 + 3·log₂ 3`）。 -/
theorem demo_cost_le :
    (Session.scanTrace Gpath3 (Session.initLSS (V := Fin 3)) [(0 : Fin 2), 1]).2.cost
      ≤ 4 * 2 + 3 * Nat.log2 3 := by
  have h := Session.scanTrace_cost_le Gpath3 (Session.initLSS (V := Fin 3)) [(0 : Fin 2), 1]
  simpa using h

end ScanUFDemo

end DLMST
