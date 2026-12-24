import NoAdvice.Tools.GeneratorPosts

/-! # What the reduction for the quadratic generator shows looks uniform

The view has a front, made of the aggregates of the sharing and the posts of its products, and a tail, made of the
masked values and the other posts. The hybrids are those for circuits, and have their numbers from the proof of
Proposition 18.2. The side of the sharing that the hidden bits do not select is removed. Then the sharing hides the
products at the inputs, which makes the front independent of the keys of the tail. So the tail can be replaced, and at
last the front. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
open Quad hiding Item

/-! ## Facts that involve no algorithm -/
section Exact
variable {X W Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Cm] [Fintype Jx] {T : Setting X W Cm Jx}

variable (T) in
/-- A uniform view is drawn table by table. -/
theorem law_views : unifOn T.views =
    law fun u : ((∀ l, T.share.space l) × ∀ o i, Bl (T.copy.win o i)) × MaskedCoins T =>
      ((fun l => (u.1.1 l : Table X), fun o i => (u.1.2 o i : Table X)),
        fun o => (((u.2.1 o).1 : Table X), fun i => ((u.2.1 o).2 i : Table X)), fun d i => (u.2.2 d i : Table X)) := by
  have posts {I : Type} [Fintype I] (b : Board X I) : unifOn (.pi Set.univ b.room) =
      law fun (u : ∀ o i, Bl (b.win o i)) o i => (u o i : Table X) :=
    ((law_pi_congr fun o => unifOn_pi fun i => Bl (b.win o i)).trans (unifOn_pi _)).symm
  have cells : unifOn (.pi Set.univ fun o => (Bl (T.w.cell o)).prod (T.opening.room o)) =
      law fun (u : ∀ o, Bl (T.w.cell o) × ∀ i, Bl (T.opening.win o i)) o =>
        (((u o).1 : Table X), fun i => ((u o).2 i : Table X)) :=
    ((law_pi_congr fun o => (law_pair Subtype.val fun (u : ∀ i, Bl (T.opening.win o i)) i => (u i : Table X)).trans
      ((congrArg _ (unifOn_pi _)).trans (unifOn_prod (Bl (T.w.cell o)) _).symm)).trans (unifOn_pi _)).symm
  rw [Setting.views, unifOn_prod, unifOn_prod, unifOn_prod, posts, posts, cells, ← unifOn_pi, ← law_pair, ← law_pair,
    ← law_pair]

/-- Products on their windows are valid factors for the copy, also after one side is replaced by 0. -/
theorem valid_live (γ : W × W → F2) {U : T.share.J → Fin 2 → Table X} (mem : ∀ j i, U j i ∈ Bl (T.share.win j i)) :
    T.share.sides.Valid (fun j => T.share.live γ U j 0, fun j => T.share.live γ U j 1) := by
  have live (j i) : T.share.live γ U j i ∈ Bl (T.share.win j i) := by
    unfold Share.live
    split_ifs
    exacts [mem j i, zero_mem _]
  exact ⟨(live · 0), (live · 1)⟩

variable (m : Quad.Print T 0 1)

/-- Four tables for each item. The one that the bits c select is the output plus the product on the selected side of the
sharing, and the other three are the tables idle. -/
def itemTables (c : W → F2) (out : Quad.Item W Cm → Table X) (idle : ∀ i, F2 × F2 → Bl (T.w.item i))
    (k : ∀ o, m.χ.Key o) : Quad.Item W Cm → F2 × F2 → Table X :=
  plantPair (·.1) c (fun i => m.itemTable k i (c i.1.1 * c i.1.2) + out i) fun i b => (idle i b : Table X)

/-- The uniform tables of the items absorb the products on the sides that are not selected. -/
theorem law_view_selected (good : T.Good) (κ : Coef X W Cm Jx) (c : W → F2) (val : Wire W Cm Jx → Table X)
    (out : Quad.Item W Cm → Table X) :
    (law fun p : m.Coins × (∀ i, F2 × F2 → Bl (T.w.item i)) =>
      m.view val p.1 (κ, plantPair (·.1) c out fun i b => p.2 i b)) =
    (unif (∀ i, F2 × F2 → Bl (T.w.item i))).bind fun idle => law fun q : m.Coins =>
      ((m.σ.pub q.1.1 (m.inputData q.2.2), m.sidePosts q.1.2 (m.prods q)),
        m.masked val (form (m.wireTable q.2.2) κ (itemTables m c out idle q.1.2)) q.2) := by
  let shift (q : m.Coins) (i) (b : F2 × F2) : Bl (T.w.item i) := ⟨_, m.itemTable_mem good q.1.2 i (b.1 * b.2)⟩
  rw [← law_comp_snd fun q => law_add_left (shift q), law_prod']
  refine Law.bind_congr _ fun idle => law_congr fun q => Prod.ext rfl
    (congrArg (fun C => m.masked val (form (m.wireTable q.2.2) κ C) q.2) (funext₂ fun i b => ?_))
  simp only [itemTables, plantPair]
  split_ifs with h
  exacts [by rw [h], add_add_cancel_left _ _]

end Exact

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X W Cm Jx β : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Cm a)] [∀ a, Fintype (Cm a)]
  [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)] [∀ a, Coded (β a)] {T : ∀ a, Setting (X a) (W a) (Cm a) (Jx a)}
  [∀ a, SettingCodes (T a)] {m : ∀ a, Quad.Print (T a) 0 1} [∀ a, PrintCodes (m a)]

omit [HasInput α] in
@[ptime] theorem USetting.live {γ : ∀ a, W a × W a → F2} {U : ∀ a, (T a).share.J → Fin 2 → Table (X a)}
    (h : USetting e T) (hγ : PTime e γ) (hU : PTime e U) : PTime e fun a => (T a).share.live (γ a) (U a) := by
  have := h.points
  have := h.org
  have := h.side
  have := hU.listed
  unfold Share.live
  ptime

variable (h : PrintHides e m) (hm : UPrint e m) (good : ∀ a, (T a).Good)
include h hm

/-! ## The front -/
section Front
variable {γ : ∀ a, W a × W a → F2} (hγ : PTime e γ) (tail : ∀ a, (∀ o, (m a).χ.Key o) → (m a).Keys → β a)
  (time : PTime (ext (ext e fun a => (m a).Keys) fun k => ∀ o, (m k.1).χ.Key o) fun q => tail q.1.1 q.2 q.1.2)
include hγ

include good time in
/-- From H₀ to H₂. If the tail depends only on the keys of the sides γ, the products on the other sides may be replaced
by 0. -/
theorem PrintHides.drop_side
    (free : ∀ a k k', (∀ o, (T a).share.side o = γ a ((T a).share.org o) → k o = k' o) → tail a k = tail a k') :
    Secure e
      (fun a => law fun q : (m a).Coins =>
        (((m a).σ.pub q.1.1 ((m a).inputData q.2.2), (m a).sidePosts q.1.2 ((m a).prods q)), tail a q.1.2 q.2))
      fun a => law fun q : (m a).Coins =>
        (((m a).σ.pub q.1.1 ((m a).inputData q.2.2), (m a).sidePosts q.1.2 ((T a).share.live (γ a) ((m a).prods q))),
          tail a q.1.2 q.2) := by
  unpack_print hm
  let U (ω : Σ k : Σ a, (m a).Keys, (m k.1).σ.Ω) := (m ω.1.1).σ.prod ω.2 ((m ω.1.1).inputData ω.1.2.2)
  have mem (ω) : ∀ j i, U ω j i ∈ _ := (m ω.1.1).σ.prod_mem ω.2 _ ((m _).valid_inputData (good _) ω.1.2.2)
  have copy := h.χ.along (e' := ext (ext e fun a => (m a).Keys) fun k => (m k.1).σ.Ω) (Extends.fst.trans .fst)
  have changed := copy.change (fun ω => (fun j => U ω j 0, fun j => U ω j 1))
    (fun ω => (fun j => (T ω.1.1).share.live (γ ω.1.1) (U ω) j 0, fun j => (T ω.1.1).share.live (γ ω.1.1) (U ω) j 1))
    (fun ω o => (T ω.1.1).share.side o = γ ω.1.1 ((T ω.1.1).share.org o)) (fun ω k => tail ω.1.1 k ω.1.2)
    (fun ω => ⟨(mem ω · 0), (mem ω · 1)⟩) (fun ω => valid_live _ (mem ω))
    (fun _ _ h => congrFun (ite_eq_left h).symm 0) (fun _ _ h => congrFun (ite_eq_left h).symm 1)
    (fun ω k k' h => by rw [free _ k k' h]) (hd := by unfold U; ptime) (hd' := by unfold U; ptime)
  have near := changed.map fun ω y => (((m ω.1.1).σ.pub ω.2 ((m ω.1.1).inputData ω.1.2.2), y.1), y.2)
  refine .law_prod' (.law_prod ?_)
  exact near

include good time in
/-- From H₂ to H₃. With only one side shown, the sharing hides the products of the input wires. -/
theorem PrintHides.hide_inputs :
    Secure e
      (fun a => law fun q : (m a).Coins =>
        (((m a).σ.pub q.1.1 ((m a).inputData q.2.2), (m a).sidePosts q.1.2 ((T a).share.live (γ a) ((m a).prods q))),
          tail a q.1.2 q.2))
      fun a => law fun q : (((∀ l, (T a).share.space l) × (m a).σ.Ω) × ∀ o, (m a).χ.Key o) × (m a).Keys =>
        ((fun l => (q.1.1.1 l : Table (X a)), (m a).sidePosts q.1.2 ((T a).share.live (γ a) ((m a).σ.prod q.1.1.2 0))),
          tail a q.1.2 q.2) := by
  unpack_print hm
  have shared := Secure.pull (e' := ext (ext e fun a => (m a).Keys) fun k => ∀ o, (m k.1).χ.Key o) h.σ fun k =>
    ⟨⟨k.1.1, γ k.1.1, (m k.1.1).inputData k.1.2.2⟩, (m _).valid_inputData (good _) _⟩
  have near := shared.map fun k y => ((y.1, (m k.1.1).sidePosts k.2 y.2), tail k.1.1 k.2 k.1.2)
  refine .law_prod' (.law_prod' ?_)
  exact near

/-- From H₄ to H₅. What is left of the front looks uniform, since the copy hides the products. -/
theorem PrintHides.front :
    Secure e
      (fun a => law fun q : ((∀ l, (T a).share.space l) × (m a).σ.Ω) × ∀ o, (m a).χ.Key o =>
        (fun l => (q.1.1 l : Table (X a)), (m a).sidePosts q.2 ((T a).share.live (γ a) ((m a).σ.prod q.1.2 0))))
      fun a => law fun u : (∀ l, (T a).share.space l) × ∀ o i, Bl ((T a).copy.win o i) =>
        (fun l => (u.1 l : Table (X a)), fun o i => (u.2 o i : Table (X a))) := by
  unpack_print hm
  have windows := hm.setting.copy.win
  have := windows.listed
  have := hm.σ.spaces
  have posts := h.χ.post (e' := ext (ext e fun a => (∀ l, (T a).share.space l) × (m a).σ.Ω) fun u => (T u.1).share.J)
    hm.setting.copyPosts hm.setting.points (Extends.fst.trans .fst) (·.2)
    (fun o => (fun j => (T o.1.1).share.live (γ o.1.1) ((m o.1.1).σ.prod o.1.2.2 0) j 0,
      fun j => (T o.1.1).share.live (γ o.1.1) ((m o.1.1).σ.prod o.1.2.2 0) j 1))
    (fun o => valid_live _ ((m _).σ.prod_mem _ 0 ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩)) .var (by ptime)
  unfold Board.unif at posts
  exact Secure.then_pair (fun a (u : (∀ l, (T a).share.space l) × (m a).σ.Ω) l => (u.1 l : Table (X a)))
    (fun a (u : ∀ l, (T a).share.space l) l => (u l : Table (X a)))
    (fun a u k => (m a).sidePosts k ((T a).share.live (γ a) ((m a).σ.prod u.2 0)))
    (fun a (u : ∀ o i, Bl ((T a).copy.win o i)) o i => (u o i : Table (X a)))
    (.of_eq fun a => law_fst fun (u : ∀ l, (T a).share.space l) l => (u l : Table (X a))) posts.family

end Front

/-! ## The whole view -/

variable {κ : ∀ a, Coef (X a) (W a) (Cm a) (Jx a)} {c : ∀ a, W a → F2}
  {val : ∀ a, Wire (W a) (Cm a) (Jx a) → Table (X a)} {out : ∀ a, Quad.Item (W a) (Cm a) → Table (X a)}
  (runs : ∀ a, Runs (T a).w.item (m a).rank (κ a) (c a) (val a) (out a)) (hκ : PTime e κ) (hval : PTime e val)
include good runs hκ hval

/-- If the tables ct of the items depend only on the keys of the sides γ, the view looks uniform. -/
theorem PrintHides.view_of_sides (γ : ∀ a, W a × W a → F2)
    (ct : ∀ a, (∀ o, (m a).χ.Key o) → Quad.Item (W a) (Cm a) → F2 × F2 → Table (X a))
    (mem : ∀ a k i b, ct a k i b ∈ Bl ((T a).w.item i))
    (free : ∀ a k k', (∀ o, (T a).share.side o = γ a ((T a).share.org o) → k o = k' o) → ct a k = ct a k')
    (hγ : PTime e γ) (hct : PTime (ext e fun a => ∀ o, (m a).χ.Key o) fun k => ct k.1 k.2) :
    Secure e (fun a => law fun q : (m a).Coins =>
        (((m a).σ.pub q.1.1 ((m a).inputData q.2.2), (m a).sidePosts q.1.2 ((m a).prods q)),
          (m a).masked (val a) (form ((m a).wireTable q.2.2) (κ a) (ct a q.1.2)) q.2))
      fun a => unifOn (T a).views := by
  unpack_print hm
  have cellWindows := hm.setting.opening.win
  have debtWindows := hm.setting.norm.win
  have := cellWindows.listed
  have := debtWindows.listed
  have := hm.σ.spaces
  let tail (a) (k : ∀ o, (m a).χ.Key o) (keys : (m a).Keys) :=
    (m a).masked (val a) (form ((m a).wireTable keys.2) (κ a) (ct a k)) keys
  have time : PTime (ext (ext e fun a => (m a).Keys) fun k => ∀ o, (m k.1).χ.Key o) fun q => tail q.1.1 q.2 q.1.2 := by
    unfold tail
    ptime
  have fixed := Extends.fst (e := e) (ι := fun a => ((∀ l, (T a).share.space l) × (m a).σ.Ω) × ∀ o, (m a).χ.Key o)
  have masked := (h.along fixed).masked (hm.pull _ fixed.code) (fun u => good u.1) (fun u => runs u.1)
    (fun u => ct u.1 u.2.2) (fun _ => mem _ _) hκ.weaken hval.weaken (by ptime)
  have last := Secure.then_pair _ _ (fun a (u : ((∀ l, (T a).share.space l) × (m a).σ.Ω) × _) => tail a u.2)
    (fun a (u : MaskedCoins (T a)) =>
      (fun o => (((u.1 o).1 : Table (X a)), fun i => ((u.1 o).2 i : Table (X a))), fun d i => (u.2 d i : Table (X a))))
    (h.front hm hγ) masked
  exact (((h.drop_side hm good hγ tail time fun a k k' same => by simp only [tail, free a k k' same]).trans
    (h.hide_inputs hm good hγ tail time)).trans last).congr (fun _ => rfl) fun a => law_views (T a)

/-- **On every run the view looks uniform.** -/
theorem PrintHides.view (hc : PTime e c) (hout : PTime e out) :
    Secure e (fun a => law fun p : (m a).Coins × (∀ i, F2 × F2 → Bl ((T a).w.item i)) =>
        (m a).view (val a) p.1 (κ a, plantPair (·.1) (c a) (out a) fun i b => p.2 i b))
      fun a => unifOn (T a).views := by
  unpack_print hm
  have item := hm.setting.item
  have fixed := Extends.fst (e := e) (ι := fun a => ∀ i, F2 × F2 → Bl ((T a).w.item i))
  have near := (h.along fixed).view_of_sides (hm.pull _ fixed.code) (fun p => good p.1) (fun p => runs p.1) hκ.weaken
    hval.weaken (fun p u => c p.1 u.1 * c p.1 u.2) (fun p => itemTables (m p.1) (c p.1) (out p.1) p.2)
    (fun p k i b => by
      simp only [itemTables, plantPair]
      split_ifs
      exacts [add_mem ((m _).itemTable_mem (good _) _ _ _) ((runs _).out_mem i), (p.2 i b).2])
    (fun p k k' h => congrArg (plantPair _ (c p.1) · _) (funext fun i => congrArg (· + out p.1 i)
      (congrFun₂ ((m p.1).χ.merged_congr _ fun o eq => h o (by rw [(Prod.mk.inj eq).1, (Prod.mk.inj eq).2])) _ _)))
    (by ptime) (by unfold itemTables plantPair; ptime)
  refine Secure.congr ?_ (fun a => law_view_selected (m a) (good a) (κ a) (c a) (val a) (out a))
    fun a => ((unif (∀ i, F2 × F2 → Bl ((T a).w.item i))).bind_const (unifOn (T a).views)).symm
  refine .bind ?_
  exact near

end NoAdvice
