import NoAdvice.Shifts.Blocks
import NoAdvice.Shifts.LaneTables

/-! # The tables of the noise factors look uniform

This is Proposition 19.2(c). The keys are replaced in the order of Three XORs, and each key hides its own block of
atoms. The coins of the sharing also reach later atoms, but only through the selected products, which the reduction
receives with its challenge. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

/-! ## Exchanging one key -/
section Keys
variable {X : Type} [Fintype X] [DecidableEq X] {T : Lane.Setting X} (m : Lane.Print T 0 1) (c : T.V → F2)
  (tab : T.Live → T.Tabs) (val : T.Live → T.Vals)

/-- The atoms under the keys k. -/
def summands (k : m.Key) : T.Atom → Table X := summand m c tab val k (m.shared c k k.2.2.2.2.1).2

/-- The keys k, with x as the key of the slot t. -/
def setSlot (t : T.Slot) (k : m.Key) (x : m.Coin t) : m.Key :=
  m.coins.symm (k.2.2.2.2.1, Function.update (m.coin k) t x)

/-- The keys k, with x as the coins of the sharing. -/
def setShare (k : m.Key) (x : m.η.Ω) : m.Key := m.coins.symm (x, m.coin k)

theorem isPart_equiv {Ω Ω' A : Type} (f : Ω ≃ Ω') {get : Ω' → A} {set : Ω' → A → Ω'} (h : IsPart get set) :
    IsPart (fun ω => get (f ω)) fun ω x => f.symm (set (f ω) x) := by
  constructor <;> simp [h.1, h.2, h.3]

theorem isPart_setSlot (t) : IsPart (m.coin · t) (setSlot m t) := isPart_equiv m.coins (isPart_update t).snd

theorem isPart_setShare : IsPart (fun k : m.Key => k.2.2.2.2.1) (setShare m) :=
  isPart_equiv m.coins (get := Prod.fst) (set := fun p x => (x, p.2))
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem coin_setSlot (t k x) : m.coin (setSlot m t k x) = Function.update (m.coin k) t x :=
  congrArg Prod.snd (m.coins.apply_symm_apply _)

/-- The products of the sharing depend on its own coins alone. -/
theorem summands_setSlot_eq (t k x) :
    summands m c tab val (setSlot m t k x) = summand m c tab val (setSlot m t k x) (m.shared c k k.2.2.2.2.1).2 := by
  have same : (setSlot m t k x).2.2.2.2.1 = k.2.2.2.2.1 := rfl
  simp only [summands, Lane.Print.shared, same, m.η.prod_congr _ (m.primData (setSlot m t k x)) (m.primData k) trivial]

variable (good : T.Good)
include good

theorem entry_setSlot (t k x) {t'} (le : Lane.slotRank c t ≤ Lane.slotRank c t') :
    m.entry c tab val (setSlot m t k x) t' = m.entry c tab val k t' :=
  m.entry_congr c tab val good t' _ _ (fun _ => rfl) fun j lt => by
    rw [coin_setSlot, Function.update_of_ne (by rintro rfl; omega)]

/-- How the parts of a slot depend on its key. -/
theorem summands_setSlot (t k x i) : summands m c tab val (setSlot m t k x) (.inl ⟨t, i⟩) =
    m.entry c tab val k t x i + Lane.sidePart (m.shared c k k.2.2.2.2.1).2 (.inl ⟨t, i⟩) := by
  simp only [summands_setSlot_eq, summand, Lane.Print.atom, Sum.elim_inl, coin_setSlot,
    entry_setSlot m c tab val good t k x le_rfl, Function.update_self]

/-- No other atom of at least the same rank depends on that key. -/
theorem summands_setSlot_later (t k x i) (other : ∀ n, .inl ⟨t, n⟩ ≠ i) (le : Lane.slotRank c t ≤ atomRank T c i) :
    summands m c tab val (setSlot m t k x) i = summands m c tab val k i := by
  rw [summands_setSlot_eq]
  refine congrArg₂ (· + ·) ?_ rfl
  obtain ⟨t', n⟩ | l := i
  · simp only [Lane.Print.atom, Sum.elim_inl, coin_setSlot, entry_setSlot m c tab val good t k x le]
    rw [Function.update_of_ne (by rintro rfl; exact other n rfl)]
  · exact congrArg (fun f : m.η.Ω → (T.share.L → Table X) × _ => (f k.2.2.2.2.1).1 l)
      (m.shared_congr c _ _ fun j lt => by
        rw [coin_setSlot, Function.update_of_ne (by rintro rfl; exact (lt.trans_le le).false)])

/-- The later atoms depend on the coins of the sharing only through the selected products. -/
theorem summands_setShare_later (k x i) (other : ∀ l, .inr l ≠ i) (le : 2 ≤ atomRank T c i) :
    summands m c tab val (setShare m k x) i = summand m c tab val k (m.shared c k x).2 i := by
  refine congrArg₂ (· + ·) ?_ rfl
  obtain ⟨t, n⟩ | l := i
  · have coin : m.coin (setShare m k x) = m.coin k := congrArg Prod.snd (m.coins.apply_symm_apply _)
    simp only [Lane.Print.atom, Sum.elim_inl, coin, m.entry_congr c tab val good t (setShare m k x) k
      (fun lt => (lt.trans_le le).false.elim) fun j _ => congrFun coin j]
  · exact (other l rfl).elim

theorem sidePart_products_mem (k : m.Key) (i) : Lane.sidePart (m.shared c k k.2.2.2.2.1).2 i ∈ T.atomSpace i := by
  dsimp only [Lane.Print.shared]
  exact Lane.sidePart_mem (Lane.valid_live _ (m.η.prod_mem _ _ (m.valid_primData good k))) i

end Keys

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {φ : α' → α} {X : α → Type}
  [∀ a, Coded (X a)] [∀ a, Fintype (X a)]

/-! ## Each key hides the parts of its slot -/

/-- The posts of a copy look uniform if its data are valid. -/
theorem posts_hide {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {σ : ∀ a, Copy (P a)} [∀ a o, Coded ((σ a).Post o)]
    {μ : ∀ a, (σ a).Maps 0 1} {d : ∀ a, (P a).Data} (h : CopyHides e μ) (hZ : Unif.Listed e fun a => X a → F2)
    (src : PTime e fun a => (σ a).src) (hd : PTime e d) (valid : ∀ a, (P a).Valid (d a)) :
    Secure (ext e fun a => (P a).O) (fun p => law fun k => (μ p.1).post p.2 k (d p.1)) fun p => (σ p.1).unif p.2 := by
  have mem (a o i) : (σ a).datum (d a) o i ∈ Bl ((σ a).win o i) := by
    unfold Copy.datum
    rcases eq : (σ a).src o i with _ | x | x
    exacts [zero_mem _, Bl.mono ((valid a).1 x) ((σ a).src_win o _ _ eq),
      Bl.mono ((valid a).2 x) ((σ a).src_win o _ _ eq)]
  exact (secure_shifted (e := ext e fun a => (P a).O) (T := fun p => (μ p.1).pad p.2)
    (V := fun p i => Bl ((σ p.1).win p.2 i)) h (fun p => (σ p.1).datum (d p.1) p.2) (fun p => mem p.1 p.2)
    (hZ.pull _ ptree_ext) (ptime_datum hZ src hd) :)

theorem shareHides_along {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {σ : ∀ a, Share (P a)} [∀ a, Coded (σ a).L]
    [∀ a, Coded (σ a).J] {η : ∀ a, (σ a).Maps (fun _ _ => True) 0 1} (h : ShareHides e η) (hφ : Extends e' e φ) :
    ShareHides e' fun a => η (φ a) :=
  let ι (a) := ((P a).O → F2) × (P a).Data
  let valid (p : Σ a, ι (φ a)) := (P (φ p.1)).Valid p.2.2
  (Secure.pull h (fun p : Subtype valid => ⟨⟨φ p.1.1, p.1.2⟩, p.2⟩)
    ((hφ.code.ext_map ι).pull _ (ptree_sub (c := valid))) fun p => hφ.same p.1.1 :)

variable [∀ a, DecidableEq (X a)] {T : ∀ a, Lane.Setting (X a)} [∀ a, LanesCoded (T a)]

/-- The five tools and the roots are secure. -/
structure LanesHide (e : α → Unif.Tree) (m : ∀ a, Lane.Print (T a) 0 1) : Prop where
  opening : OpenHides e fun a => (m a).ν
  norm : CopyHides e fun a => (m a).μ₁
  second : CopyHides e fun a => (m a).μ₂
  share : ShareHides e fun a => (m a).η
  third : CopyHides e fun a => (m a).μ₃
  roots : Secure (ext e fun a => (T a).PRoot) (fun p => law ((m p.1).p p.2)) fun p => unifOn (Bl ((T p.1).pWin p.2))

variable {m : ∀ a, Lane.Print (T a) 0 1}

theorem LanesHide.pull (h : LanesHide e m) (hφ : Extends e' e φ) : LanesHide e' fun a => m (φ a) where
  opening := (secure_along h.opening hφ :)
  norm := (secure_along h.norm hφ :)
  second := (secure_along h.second hφ :)
  share := (shareHides_along h.share hφ :)
  third := (secure_along h.third hφ :)
  roots := (secure_along h.roots hφ :)

variable [∀ a, KeysCoded (m a)] {c : ∀ a, (T a).V → F2} {tab : ∀ a, (T a).Live → (T a).Tabs}
  {val : ∀ a, (T a).Live → (T a).Vals}

variable (e m c tab val) in
/-- The tools are computed and secure, the hidden bits c are known, and the wire tables of the branching programs are
computed from the selected tables. -/
structure LanesRun : Prop where
  tools : ULaneTools e m
  hides : LanesHide e m
  good : ∀ a, (T a).Good
  bits : PTime e c
  tabs : PTime (ext e fun a => (T a).Live) fun p => tab p.1 p.2
  vals : PTime (ext e fun a => (T a).Live) fun p => val p.1 p.2
  runs : ∀ a k, ∃ rv, Lane.Setting.Runs (c a) rv ((m a).live k (c a)) (tab a ((m a).live k (c a)))
    (val a ((m a).live k (c a)))

namespace LanesRun
variable (h : LanesRun e m c tab val) {k : ∀ a, (m a).Key}
include h

theorem weaken (ι : α → Type) [∀ a, Coded (ι a)] :
    LanesRun (ext e ι) (fun p => m p.1) (fun p => c p.1) (fun p => tab p.1) fun p => val p.1 :=
  have one := (ptree_ext (e := e) (ι := ι)).ext_map fun a => (T a).Live
  ⟨h.tools.pull _ ptree_ext, h.hides.pull .fst, fun p => h.good p.1, h.bits.weaken, (h.tabs.pull _ one :),
    (h.vals.pull _ one :), fun p => h.runs p.1⟩

theorem tabsAt (hk : PTime e k) : PTime e fun a => tab a ((m a).live (k a) (c a)) :=
  PTime.subst (f := tab) h.tabs (h.tools.live hk h.bits)

theorem valsAt (hk : PTime e k) : PTime e fun a => val a ((m a).live (k a) (c a)) :=
  PTime.subst (f := val) h.vals (h.tools.live hk h.bits)

/-- A root hides the table under it. -/
theorem root_hides (hk : PTime e k) : Secure (ext e fun a => (T a).PRoot)
    (fun p => law fun x (_ : Unit) => (m p.1).p p.2 x + (m p.1).under (k p.1) p.2)
    fun p => unifIn fun _ : Unit => Bl ((T p.1).pWin p.2) :=
  (secure_shifted (secure_unit h.hides.roots) (fun p _ => (m p.1).under (k p.1) p.2)
    (fun p _ => (m p.1).under_mem (h.good _) _ _) (h.tools.lanes.points.pull _ ptree_ext)
    (.pi_const fun _ => h.tools.under hk) :)

/-- The value of a cell hides the table under it, even beside the posts of the cell. -/
theorem cell_hides (hk : PTime e k) : Secure (ext e fun a => (T a).Cell)
    (fun p => law fun x (o : Option ((T p.1).opening.Post p.2)) =>
      o.elim ((m p.1).ν.value p.2 x) ((m p.1).ν.post p.2 x) +
        o.elim ((m p.1).underCell (c p.1) (val p.1) (k p.1) p.2) fun _ => 0)
    fun p => unifIn fun o : Option ((T p.1).opening.Post p.2) => (T p.1).partSpace (.cell p.2) o := by
  have hZ := h.tools.lanes.points
  have posts := h.tools.lanes.opening.win.listed
  have under := h.tools.underCell hk h.bits (h.valsAt hk)
  have plain : Secure (ext e fun a => (T a).Cell)
      (fun p => law fun x (o : Option ((T p.1).opening.Post p.2)) =>
        o.elim ((m p.1).ν.value p.2 x) ((m p.1).ν.post p.2 x))
      fun p => unifIn fun o : Option ((T p.1).opening.Post p.2) => (T p.1).partSpace (.cell p.2) o := by
    refine (Secure.map h.hides.opening fun p y (o : Option ((T p.1).opening.Post p.2)) => o.elim y.1 y.2).congr
      (fun _ => rfl) fun p => ?_
    rw [(h.good p.1).cell]
    exact (Lane.unifIn_option ((T p.1).partSpace (.cell p.2))).symm
  have mem (a x) (o : Option ((T a).opening.Post x)) :
      o.elim ((m a).underCell (c a) (val a) (k a) x) (fun _ => 0) ∈ (T a).partSpace (.cell x) o := by
    obtain ⟨_, runs⟩ := h.runs a (k a)
    obtain _ | _ := o
    · obtain _ | _ | x := x
      exacts [zero_mem _, zero_mem _, (m a).hat_mem (h.good a) _ _ (runs.tailVal_mem (h.good a)) _ _ _]
    · exact zero_mem _
  exact (secure_shifted plain _ fun p => mem p.1 p.2 :)

/-- Whatever the other keys k are, the key of a slot makes its parts look uniform. -/
theorem entry_hides (hk : PTime e k) : Secure (ext e fun a => (T a).Slot)
    (fun p => law ((m p.1).entry (c p.1) (tab p.1) (val p.1) (k p.1) p.2)) fun p => unifIn ((T p.1).partSpace p.2) := by
  have lanes := h.tools.lanes
  have debt := posts_hide h.hides.norm lanes.points lanes.normSrc (h.tools.normData hk (h.tabsAt hk))
    fun a => (h.runs a (k a)).elim fun _ runs => (m a).valid_normData (h.good a) _ runs.tab_mem
  have pair := posts_hide h.hides.second lanes.points lanes.secondSrc (h.tools.pairData hk)
    fun a => (m a).valid_pairData (h.good a) _
  have side := posts_hide h.hides.third lanes.points lanes.thirdSrc (h.tools.otherSides hk h.bits)
    fun a => Lane.valid_live _ ((m a).η.prod_mem _ _ ((m a).valid_primData (h.good a) _))
  let μ (a) (t : (T a).Slot) := law ((m a).entry (c a) (tab a) (val a) (k a) t)
  let ν (a) (t : (T a).Slot) := unifIn ((T a).partSpace t)
  exact slotCases T (fun ι _ t => Secure (ext e ι) (fun p => μ p.1 (t p.1 p.2)) fun p => ν p.1 (t p.1 p.2))
    (fun t => Secure.sum (μ := fun p => μ p.1 (t p.1 p.2)) (ν := fun p => ν p.1 (t p.1 p.2)))
    (h.root_hides hk :) (h.cell_hides hk :) debt pair side
    (Secure.of_eq fun p => Lane.unifIn_unit ((T p.1).H₀ p.2))
    (Secure.of_eq fun p => Lane.unifIn_unit ((T p.1).Q₀ p.2.1 p.2.2))

/-! ## The hybrid argument -/

theorem summand {U : ∀ a, (T a).share.J → Fin 2 → Table (X a)} (hk : PTime e k) (hU : PTime e U) :
    PTime e fun a => summand (m a) (c a) (tab a) (val a) (k a) (U a) :=
  h.tools.summand hk h.bits (h.tabsAt hk) (h.valsAt hk) hU

/-- To replace a part of the slot t, draw all the other keys. -/
theorem replaceable_part {t : ∀ a, (T a).Slot} {j : ∀ a, (T a).Part (t a)} (ht : PTime e t) (hj : PTime e j) :
    Replaceable e (fun a => summands (m a) (c a) (tab a) (val a)) (fun a => (T a).atomSpace)
      (fun a => atomRank (T a) (c a)) fun a => .inl ⟨t a, j a⟩ := by
  have lanes := h.tools.lanes
  have drawn := h.weaken fun a => (m a).Key
  have products := drawn.tools.products .var drawn.bits
  have parts : Unif.Listed e fun a => (T a).Part (t a) := (lanes.partClass.listed.pull _ ht.ptree_ext :)
  have block : PTime e fun a i => (.inl ⟨t a, i⟩ : (T a).Atom) := by ptime
  have hides := secure_shifted
    ((drawn.entry_hides .var).pull (fun p : Σ a, (m a).Key => ⟨p, t p.1⟩) ht.weaken.ptree_ext)
    (fun p i => Lane.sidePart ((m p.1).shared (c p.1) p.2 p.2.2.2.2.2.1).2 (.inl ⟨t p.1, i⟩))
    (fun p i => sidePart_products_mem _ _ (h.good p.1) p.2 (.inl ⟨t p.1, i⟩)) drawn.tools.lanes.points
    (.lam (parts.pull _ ptree_ext) ((drawn.tools.lanes.sidePart products).weaken.app _ _ block.weaken.unlam))
  exact replaceable_block (fun a => isPart_setSlot (m a) (t a)) (fun a i => (.inl ⟨t a, i⟩ : (T a).Atom))
    (fun _ => Sum.inl_injective.comp sigma_mk_injective) j (fun a => summands_setSlot_later _ _ _ _ (h.good a) _)
    (hides.congr (fun p => law_congr fun x => funext (summands_setSlot _ _ _ _ (h.good p.1) _ p.2 x)) fun _ => rfl)
    lanes.points h.tools.coins lanes.atomCoins (lanes.atomRank h.bits) block hj (drawn.summand .var products :)

/-- To replace an aggregate of the sharing, draw the keys of all the slots. -/
theorem replaceable_shared {l : ∀ a, (T a).share.L} (hl : PTime e l) :
    Replaceable e (fun a => summands (m a) (c a) (tab a) (val a)) (fun a => (T a).atomSpace)
      (fun a => atomRank (T a) (c a)) fun a => .inr (l a) := by
  have lanes := h.tools.lanes
  have drawn := h.weaken fun a => (m a).Key
  have sides : PTime e fun a (u : (T a).Prim) => c a u.2 := by have := h.bits; ptime
  have hides := Secure.pull h.hides.share (e' := ext e fun a => (m a).Key)
    (fun p => ⟨⟨p.1, fun u => c p.1 u.2, (m p.1).primData p.2⟩, (m p.1).valid_primData (h.good _) p.2⟩)
    (ptree_ext.node (sides.weaken.pair (drawn.tools.primData .var)))
  exact replaceable_beside (fun a => isPart_setShare (m a)) (fun a l => (.inr l : (T a).Atom))
    (fun _ => Sum.inr_injective) l (fun a k x => ((m a).shared (c a) k x).2)
    (fun a => Shifts.summand (m a) (c a) (tab a) (val a))
    (U := fun a x => (T a).share.live (fun u => c a u.2) ((m a).η.prod x 0))
    (fun a => summands_setShare_later _ _ _ _ (h.good a))
    (hides.congr (fun _ => law_congr fun _ => Prod.ext (funext fun _ => add_zero _) rfl) fun _ => rfl)
    lanes.points h.tools.coins lanes.atomCoins (lanes.atomRank h.bits) (.lam lanes.shared PTime.var.inr) hl
    ((drawn.weaken fun p => (T p.1).share.J → Fin 2 → Table (X p.1)).summand PTime.var.weaken .var :)

end LanesRun

/-- **The revealed tables of the noise factors look uniform in their spaces** (Proposition 19.2(c)). -/
theorem lanes_hide (h : ULaneTools e m) (good : ∀ a, (T a).Good) (hc : PTime e c)
    (ht : PTime (ext e fun a => (T a).Live) fun p => tab p.1 p.2)
    (hv : PTime (ext e fun a => (T a).Live) fun p => val p.1 p.2) (hides : LanesHide e m)
    (runs : ∀ a k, ∃ rv, Lane.Setting.Runs (c a) rv ((m a).live k (c a)) (tab a ((m a).live k (c a)))
      (val a ((m a).live k (c a)))) :
    Secure e (fun a => law fun k => (m a).shown k (c a) (tab a ((m a).live k (c a))) (val a ((m a).live k (c a))))
      fun a => unifIn (T a).space := by
  have run : LanesRun e m c tab val := ⟨h, hides, good, hc, ht, hv, runs⟩
  have part := (run.weaken fun a => Σ t, (T a).Part t).replaceable_part PTime.var.sigmaFst PTime.var.sigmaSnd
  have shared := (run.weaken fun a => (T a).share.L).replaceable_shared .var
  have atoms := secure_of_replaceable (T := fun a => summands (m a) (c a) (tab a) (val a))
    (V := fun a => (T a).atomSpace) (rk := fun a => atomRank (T a) (c a))
    (Secure.sum part shared) (h.lanes.atomRank hc)
    h.lanes.atomCoins
  exact secure_sums atoms (fun a => (T a).atomClass)
    (fun a k o => by unfold summands summand; convert (m a).shown_eq (c a) (tab a) (val a) k o)
    (fun a => (T a).space_eq) h.lanes.points h.lanes.shown h.lanes.atomClass

end NoAdvice.Shifts
