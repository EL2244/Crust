import ShieldedLedger.GhostSetUnread
/-! The relation on 64-bit words: +, - mod 2^64, a <= b read from the carry of b + not a + 1, packing mod 2^64.
    The fields of a packed word are words of their own, each with a range check; cut_scope and cut_flags show that cutting them
    from the packed word gives the same values.
    A range check that is switched off leaves only "is a word". sw, act stay bits; idx is four path bits. -/
namespace ShieldedLedgerModel.Word
open Tm (z H n)

structure Sw where
  v : Bool := true
  amt : Bool := true
  mode : Bool := true
  amtLe : Bool := true
  mintV : Bool := true
  t : Bool := true
  v' : Bool := true
  u : Bool := true
  lo : Bool := true     -- range check on the scope word
  hi : Bool := true
  D : Bool := true
  cap : Bool := true
  aHi : Bool := true
  needPos : Bool := true
  lu : Bool := true     -- opened link
  lopn : Bool := true
  llo : Bool := true
  lhi : Bool := true
  lD : Bool := true
  lcap : Bool := true
  lneed : Bool := true
  llast : Bool := true
  h : Bool := true
  phi : Bool := true
  pub : Bool := true
  init : Bool := true

def add (a b : Nat) : Nat := (a + b) % 2^64
def sub (a b : Nat) : Nat := (a + 2^64 - b) % 2^64
abbrev le (a b : Nat) : Prop := (b + (2^64 - 1 - a) + 1) / 2^64 = 1
abbrev rng (b : Bool) (x k : Nat) : Prop := x < (if b then k else 2^64)
def encW (s : Sc) : Tm := n ((s.lo + 4096 * s.hi + 16777216 * s.D) % 2^64) ∥ n s.cap
def msgW (sh : Tm) (s : Sc) : Tm := H .msg (sh ∥ encW s)
def lkW (salt : Tm) (s : St) : Tm :=
  H .lk (salt ∥ n s.u ∥ encW s.sc ∥ n ((s.opn + 256 * s.need + 65536 * s.last) % 2^64) ∥ s.pol)
def valW (o : Opening) : Nat := if o.mode = 0 then sub o.v o.amt else o.amt
def needW (st : St) (x : Act) : Nat := if x.act then sub (need1 st x) 1 else need1 st x
def uW (st : St) (x : Act) : Nat := sub (add st.u (valW x.o)) x.v'
def initW (pub : Int) : St := { u := sub (2^62) (pub % 2^64).toNat }

def openingOKw (W : Sw) (E : Env) (x : Act) : Prop :=
  x.o.t ≠ 0 ∧ rng W.t x.o.t 16 ∧ (x.nf = x.o.nf x.alg ∧ x.alg ∈ E.algs) ∧ rng W.v x.o.v (2^51) ∧ rng W.amt x.o.amt (2^51) ∧
  rng W.mode x.o.mode 2 ∧ (W.amtLe → x.o.mode = 0 → le x.o.amt x.o.v) ∧ (W.mintV → x.o.mode = 1 → x.o.v = 0)
def memberOKw (E : Env) (P : Pub) (x : Act) : Prop := valW x.o = 0 ∨ noteAt E.depth x.pos P.root = some (x.o.lam x.alg)
def outputOKw (W : Sw) (x : Act) : Prop := x.cm = cmT x.v' x.nf x.rcm' x.pk' ∧ rng W.v' x.v' (2^51)
def scopeOKw (W : Sw) (P : Pub) (a : Nat) (st : St) (x : Act) : Prop :=
  (st.opn = 0 → (rng W.lo x.sc.lo 4096 ∧ rng W.hi x.sc.hi 4096 ∧ rng W.D x.sc.D (2^32) ∧ rng W.cap x.sc.cap (2^51)) ∧
    x.sc.lo = a ∧ x.sw = true) ∧
  (W.aHi → le a (curSc st x).hi) ∧ (le (add P.h 64) (curSc st x).D ∧ le (curSc st x).D (add P.h 1216)) ∧
  (a = 0 → le P.phi (curSc st x).cap ∧ le (curSc st x).cap x.v')
def rowOKw (W : Sw) (E : Env) (P : Pub) (st : St) (x : Act) : Prop :=
  Row {} E x ∧ (x.act = true → (W.needPos → need1 st x ≠ 0) ∧ x.msg = msgW P.sh (curSc st x) ∧
    keyAt 4 x.idx x.o.kr = some (H .pl x.ak) ∧ le (last1 st x) x.idx)
def policyOKw (E : Env) (st : St) (x : Act) : Prop := policyOK {} E st x
instance : Decidable (openingOKw W E x) := by unfold openingOKw; infer_instance
instance : Decidable (memberOKw E P x) := by unfold memberOKw; infer_instance
instance : Decidable (outputOKw W x) := by unfold outputOKw; infer_instance
instance : Decidable (scopeOKw W P i st x) := by unfold scopeOKw; infer_instance
instance : Decidable (policyOKw E st x) := by unfold policyOKw; infer_instance
instance : Decidable (rowOKw W E P st x) := by unfold rowOKw; infer_instance
def ActW (W : Sw) (E : Env) (P : Pub) (a : Nat) (st : St) (x : Act) : Prop :=
  openingOKw W E x ∧ memberOKw E P x ∧ outputOKw W x ∧ scopeOKw W P a st x ∧ policyOKw E st x ∧ rowOKw W E P st x ∧
  (a = (curSc st x).hi → needW st x = 0) ∧ rng W.u (uW st x) (2^63)
instance : Decidable (ActW W E P i st x) := by unfold ActW; infer_instance
def nextW (E : Env) (a : Nat) (st : St) (x : Act) : St :=
  if a = (curSc st x).hi then { u := uW st x, need := needW st x }
  else { u := uW st x, opn := 1, sc := curSc st x, pol := pol1 E st x, need := needW st x, last := last2 st x }
def okW (W : Sw) (s : St) : Prop := rng W.lu s.u (2^63) ∧ rng W.lopn s.opn 2 ∧
  (rng W.llo s.sc.lo 4096 ∧ rng W.lhi s.sc.hi 4096 ∧ rng W.lD s.sc.D (2^32) ∧ rng W.lcap s.sc.cap (2^51)) ∧
  rng W.lneed s.need 256 ∧ rng W.llast s.last 256
instance : Decidable (okW W s) := by unfold okW; infer_instance
def midW (E : Env) (i : Nat) (c : Cell) : St := nextW E (2*i) c.stIn c.a0
def outW (E : Env) (i : Nat) (c : Cell) : St := nextW E (2*i+1) (midW E i c) c.a1
def PubW (W : Sw) (P : Pub) (i m : Nat) : Prop :=
  i < m ∧ m ≤ 2048 ∧ rng W.h P.h (2^32 - 64) ∧ rng W.phi P.phi (2^51) ∧ (-2^63 ≤ P.pub ∧ P.pub < 2^63) ∧ (W.pub → -2^51 < P.pub ∧ P.pub < 2^51)
instance : Decidable (PubW W P i m) := by unfold PubW; infer_instance
def CellOKw (W : Sw) (E : Env) (P : Pub) (i m : Nat) (c : Cell) : Prop :=
  PubW W P i m ∧
  (i = 0 → c.lkIn = z ∧ okW W c.stIn ∧ (W.init → c.stIn = initW P.pub)) ∧
  (i ≠ 0 → c.lkIn = lkW c.saltIn c.stIn ∧ okW W c.stIn) ∧
  ActW W E P (2*i) c.stIn c.a0 ∧ ActW W E P (2*i+1) (midW E i c) c.a1 ∧
  (i + 1 = m → (outW E i c).u = 2^62 ∧ (outW E i c).opn = 0 ∧ c.lkOut = z) ∧
  (i + 1 ≠ m → c.lkOut = lkW c.saltOut (outW E i c))
instance : Decidable (CellOKw W E P i m c) := by unfold CellOKw; infer_instance
def CellsOKw (W : Sw) (E : Env) (P : Pub) (m : Nat) : Nat → List Cell → Prop
  | _, [] => True
  | i, c :: l => CellOKw W E P i m c ∧ (∀ c' ∈ l.head?, c.lkOut = c'.lkIn) ∧ CellsOKw W E P m (i+1) l
instance decW : (i : Nat) → (l : List Cell) → Decidable (CellsOKw W E P m i l)
  | _, [] => isTrue trivial
  | i, _ :: l => by unfold CellsOKw; have := decW (W := W) (E := E) (P := P) (m := m) (i+1) l; infer_instance

/-! ## all switches on: the same relation -/
theorem le_iff {a b} (ha : a < 2^64) (hb : b < 2^64) : le a b ↔ a ≤ b := by unfold le; omega
theorem sub_eq {a b} (ha : a < 2^64) (h : b ≤ a) : sub a b = a - b := by unfold sub; omega
theorem add_eq {a b} (h : a + b < 2^64) : add a b = a + b := by unfold add; omega
theorem enc_eq {s : Sc} (h : s.ok) : encW s = s.enc := by
  obtain ⟨a, b, c, _⟩ := h
  unfold encW Sc.enc; rw [Nat.mod_eq_of_lt (by omega)]
theorem lk_eq {x} {s : St} (h : s.ok) : lkW x s = lkT x s := by
  have e := enc_eq h.2.2.1
  obtain ⟨_, a, _, b, c⟩ := h
  unfold lkW lkT; rw [e, Nat.mod_eq_of_lt (by omega)]
theorem init_eq {p : Int} (a : -2^51 < p) (b : p < 2^51) : initW p = initSt p := by
  unfold initW initSt sub; congr 1; omega
variable {E : Env} {P : Pub}
theorem openingOKw_iff {x} : openingOKw {} E x ↔ openingOK {} E x := by
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    have b : _ < 16 := b; have d : _ < 2^51 := d; have e : _ < 2^51 := e; have f : _ < 2 := f
    have g := fun m => (le_iff (by omega) (by omega)).1 (g rfl m)
    have h := h rfl
    exact ⟨fun _ => by omega, by omega, c, d, e, fun _ => by omega⟩
  · rintro ⟨a, b, c, d, e, f⟩
    have a := a rfl; have f := f rfl
    exact ⟨by omega, show _ < 16 by omega, c, d, e, show _ < 2 by omega,
      fun _ m => (le_iff (by omega) (by omega)).2 (by omega), fun _ m => by omega⟩
theorem val_eq {x} (h : openingOK {} E x) : valW x.o = x.o.val ∧ x.o.val < 2^51 := by
  obtain ⟨_, _, _, d, e, f⟩ := h
  have f := f rfl
  unfold valW Opening.val; split
  · exact ⟨sub_eq (by omega) (by omega), by omega⟩
  · exact ⟨rfl, e⟩
theorem small {st : St} {x : Act} (hs : st.ok) (ht : x.o.t ≤ 15) (hc : st.opn = 0 → x.sc.ok) :
    (curSc st x).ok ∧ need1 st x < 256 ∧ last1 st x < 256 := by
  obtain ⟨_, _, a, b, c⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · unfold curSc; split
    · exact hc ‹_›
    · exact a
  · unfold need1; split <;> omega
  · unfold last1; split <;> omega
theorem need_eq {st x} (h : need1 st x < 256) (p : x.act = true → 0 < need1 st x) : needW st x = need2 st x := by
  unfold needW need2; split
  · exact sub_eq (by omega) (p ‹_›)
  · rfl

theorem act_sound {i st x} (hs : St.ok st) (hi : i < 4096) (hh : P.h + 64 < 2^32) (hp : P.phi < 2^51)
    (h : ActW {} E P i st x) : ActOK {} E P i st x := by
  obtain ⟨s1, s2, ⟨o1, o2⟩, ⟨a1, a2, ⟨a3, a4⟩, a5⟩, b, ⟨c1, c2⟩, d, e⟩ := h
  have s1 := openingOKw_iff.1 s1
  obtain ⟨v1, v2⟩ := val_eq s1
  have o2 : x.v' < 2^51 := o2
  obtain ⟨k, k5, k6⟩ := small hs s1.2.1 fun o => (a1 o).1
  have ⟨k1, k2, k3, k4⟩ := k
  have ne := need_eq k5 fun a => Nat.pos_of_ne_zero ((c2 a).1 rfl)
  rw [add_eq (by omega)] at a3 a4
  have e : uW st x < 2^63 := e
  have hu := hs.1
  unfold uW at e; rw [v1, add_eq (by omega)] at e; unfold sub at e
  refine ⟨s1, fun _ => v1 ▸ s2, ⟨o1, o2⟩, ⟨fun o => ⟨(a1 o).1, fun _ => (a1 o).2.1, fun _ => (a1 o).2.2⟩,
    (le_iff (by omega) (by omega)).1 (a2 rfl), ⟨fun _ => (le_iff (by omega) (by omega)).1 a3,
    fun _ => (le_iff (by omega) (by omega)).1 a4⟩, fun z => ⟨fun _ => (le_iff (by omega) (by omega)).1 (a5 z).1,
    fun _ => (le_iff (by omega) (by omega)).1 (a5 z).2⟩⟩, b, ⟨c1, fun a => ?_⟩, fun a _ => ne ▸ d a, by omega, by omega⟩
  obtain ⟨r1, r2, r3, r4⟩ := c2 a
  have := keyAt_lt r3
  have := (le_iff (by omega) (by omega)).1 r4
  exact ⟨Nat.pos_of_ne_zero (r1 rfl), fun _ => by rw [r2, msgW, enc_eq k]; rfl, fun _ => r3, fun _ => by omega⟩

theorem act_complete {i st x} (hs : St.ok st) (hh : P.h + 64 < 2^32)
    (h : ActOK {} E P i st x) : ActW {} E P i st x ∧ nextW E i st x = next E i st x := by
  obtain ⟨s1, s2, ⟨o1, o2⟩, ⟨a1, a2, ⟨a3, a4⟩, a5⟩, b, ⟨c1, c2⟩, d, e1, e2⟩ := h
  obtain ⟨v1, v2⟩ := val_eq s1
  obtain ⟨k, k5, k6⟩ := small hs s1.2.1 fun o => (a1 o).1
  have ⟨k1, k2, k3, k4⟩ := k
  have ne := need_eq k5 fun a => (c2 a).1
  have hu := hs.1
  have ue : uW st x = st.u + x.o.val - x.v' := by
    unfold uW; rw [v1, add_eq (by omega), sub_eq (by omega) e1]
  have a3 := a3 rfl; have a4 := a4 rfl
  refine ⟨⟨openingOKw_iff.2 s1, by unfold memberOKw; rw [v1]; exact s2 rfl, ⟨o1, o2⟩,
    ⟨fun o => ⟨(a1 o).1, (a1 o).2.1 rfl, (a1 o).2.2 rfl⟩, fun _ => (le_iff (by omega) (by omega)).2 a2, ?_, fun z => ?_⟩,
    b, ⟨c1, fun a => ?_⟩, fun a => ne ▸ d a rfl, ue ▸ e2⟩, by unfold nextW next; rw [ue, ne]⟩
  · rw [add_eq (by omega), add_eq (by omega)]
    exact ⟨(le_iff (by omega) (by omega)).2 a3, (le_iff (by omega) (by omega)).2 a4⟩
  · have := (a5 z).1 rfl; have := (a5 z).2 rfl
    exact ⟨(le_iff (by omega) (by omega)).2 (by omega), (le_iff (by omega) (by omega)).2 (by omega)⟩
  · obtain ⟨r1, r2, r3, r4⟩ := c2 a
    have := keyAt_lt (r3 rfl); have := r4 rfl
    exact ⟨fun _ => by omega, by rw [r2 rfl, msgW, enc_eq k]; rfl, r3 rfl, (le_iff (by omega) (by omega)).2 (by omega)⟩

theorem cell_iff {i m c} : CellOKw {} E P i m c ↔ CellOK {} E P i m c := by
  constructor
  · rintro ⟨⟨p1, p2, p3, p4, _, p5⟩, a, b, c0, c1, d, e⟩
    have p3 : P.h < 2^32 - 64 := p3
    have p4 : P.phi < 2^51 := p4
    have p5 := p5 rfl
    have ok : c.stIn.ok := if z : i = 0 then (a z).2.1 else (b z).2
    have h0 := act_sound ok (by omega) (by omega) p4 c0
    have m0 : midW E i c = c.mid E i := (act_complete ok (by omega) h0).2
    have ok1 : (c.mid E i).ok := next_ok ok h0.af
    rw [m0] at c1
    have h1 := act_sound ok1 (by omega) (by omega) p4 c1
    have m1 : outW E i c = c.out E i := by unfold outW; rw [m0]; exact (act_complete ok1 (by omega) h1).2
    rw [m1] at d e
    exact ⟨⟨p1, p2, by omega, p4, p5⟩, fun z => ⟨(a z).1, init_eq p5.1 p5.2 ▸ (a z).2.2 rfl⟩,
      fun z => ⟨lk_eq ok ▸ (b z).1, fun _ => ok⟩, h0, h1, fun z => ⟨fun _ => (d z).1, fun _ => (d z).2.1, (d z).2.2⟩,
      fun z => (e z).trans (lk_eq (next_ok ok1 h1.af))⟩
  · rintro ⟨⟨p1, p2, p3, p4, p5⟩, a, b, h0, h1, d, e⟩
    have ok : c.stIn.ok := if z : i = 0 then (a z).2 ▸ init_ok p5.1 else (b z).2 rfl
    obtain ⟨c0, m0⟩ := act_complete ok p3 h0
    have m0 : midW E i c = c.mid E i := m0
    have ok1 : (c.mid E i).ok := next_ok ok h0.af
    obtain ⟨c1, m1⟩ := act_complete ok1 p3 h1
    have m1 : outW E i c = c.out E i := by unfold outW; rw [m0]; exact m1
    refine ⟨⟨p1, p2, show _ < 2^32 - 64 by omega, p4, by omega, fun _ => p5⟩,
      fun z => ⟨(a z).1, ok, fun _ => (a z).2.trans (init_eq p5.1 p5.2).symm⟩,
      fun z => ⟨(b z).1.trans (lk_eq ok).symm, ok⟩, c0, m0 ▸ c1, ?_, ?_⟩ <;> rw [m1]
    · exact fun z => ⟨(d z).1 rfl, (d z).2.1 rfl, (d z).2.2⟩
    · exact fun z => (e z).trans (lk_eq (next_ok ok1 h1.af)).symm
/-- the word-level relation is the integer relation, so every theorem transfers -/
theorem cells_iff_word {m} : ∀ (l : List Cell) i, CellsOKw {} E P m i l ↔ CellsOK {} E P m i l
  | [], _ => Iff.rfl
  | _ :: l, i => and_congr cell_iff (and_congr ⟨fun h _ => h, fun h => h rfl⟩ (cells_iff_word l (i+1)))

/-! ## idle checks -/
/-- v, amt, mode, amt <= v, v = 0 all off: on a valid chain the counted value is still the leaf's, below 2^51 -/
theorem in_idle {s} (h : Reach {} E s) {g} {o : Opening} (hv : o.v < 2^64) (ha : o.amt < 2^64)
    (src : valW o = 0 ∨ o.lam g ∈ s.leaves) : valW o = valOf (o.lam g) ∧ valW o < 2^51 := by
  rw [valOf_lam]
  rcases src with e | m
  · refine ⟨?_, by omega⟩
    unfold valW sub at e; unfold valW sub Opening.val; split <;> simp_all <;> omega
  · rcases leaf_range h _ m with ⟨v, _, _, _, amt, e, a, b⟩ | ⟨_, mu, _, _, e, a, b⟩ <;>
      simp only [Opening.lam, Opening.cm, leafT, cmT, Tm.H.injEq, Tm.p.injEq, Tm.n.injEq, true_and] at e <;>
      unfold valW sub Opening.val <;> split <;> omega
/-- D's width (range check and link) is implied up to 33 bits by the two-sided test -/
theorem D_idle {h D} (hh : h < 2^32) (hD : D < 2^64) (a : le (add h 64) D) (b : le D (add h 1216)) :
    h + 64 ≤ D ∧ D ≤ h + 1216 := by unfold le add at *; omega
/-- hi's width: with lo in range an alias keeps lo and hi mod 2^12, so the range closes only at the signed hi,
    and the closing action tests the signed D -/
theorem hi_idle {s t : Sc} (hs : s.ok) (hl : t.lo < 4096) (e : encW t = encW s) :
    t.lo = s.lo ∧ t.hi % 4096 = s.hi ∧ t.cap = s.cap ∧ (t.hi < 4096 → t.D < 2^40 → t.D = s.D) := by
  obtain ⟨a, b, c, _⟩ := hs
  simp only [encW, Tm.p.injEq, Tm.n.injEq] at e
  omega
/-- a word that passes the mask 2^56 - 1 is the packing of the three fields cut from it, which are in range, and of no others in range -/
theorem cut_scope {w : Nat} (h : w < 2^56) (lo hi D : Nat) :
    (lo < 4096 ∧ hi < 4096 ∧ D < 2^32 ∧ (lo + 4096 * hi + 16777216 * D) % 2^64 = w) ↔
      (lo = w % 4096 ∧ hi = w / 4096 % 4096 ∧ D = w / 16777216 % 2^32) := by omega
theorem scope_masked {lo hi D : Nat} (a : lo < 4096) (b : hi < 4096) (c : D < 2^32) :
    (lo + 4096 * hi + 16777216 * D) % 2^64 < 2^56 := by omega
/-- the same for the word of flags, which has no bits outside its three fields -/
theorem cut_flags {w : Nat} (opn need last : Nat) :
    (opn < 2 ∧ need < 256 ∧ last < 256 ∧ (opn + 256 * need + 65536 * last) % 2^64 = w) ↔
      (opn = w % 2 ∧ need = w / 256 % 256 ∧ last = w / 65536 % 256 ∧ w = w % 2 + 256 * (w / 256 % 256) + 65536 * (w / 65536 % 256)) := by omega
/-- lo: a range opens at lo = a, and a is below 4096 -/
theorem lo_idle {W P i m a lo} (h : PubW W P i m) (ha : a ≤ 2 * i + 1) (e : lo = a) : lo < 4096 := by
  obtain ⟨_, _, _⟩ := h; omega
/-- cap and phi: where they are read, the output's range bounds both -/
theorem cap_idle {phi cap v} (hp : phi < 2^64) (hc : cap < 2^64) (hv : v < 2^51) (a : le phi cap) (b : le cap v) :
    phi ≤ cap ∧ cap ≤ v ∧ cap < 2^51 ∧ phi < 2^51 := by unfold le at *; omega
/-- a link fixes u and cap, which have words of their own; with opn and need in range it fixes them too, and last can only be read
    higher, which refuses more rows -/
theorem link_idle {x y} {s t : St} (hs : s.ok) (ho : t.opn < 2) (hn : t.need < 256) (e : lkW x t = lkW y s) :
    t.u = s.u ∧ t.sc.cap = s.sc.cap ∧ t.opn = s.opn ∧ t.need = s.need ∧ s.last ≤ t.last := by
  obtain ⟨_, a, _, b, c⟩ := hs
  simp only [lkW, encW, Tm.H.injEq, Tm.p.injEq, Tm.n.injEq] at e
  omega
/-- pub: for a signed word, the range of the first u makes the subtraction exact -/
theorem pub_idle {p : Int} (a : -2^63 ≤ p) (b : p < 2^63) (h : (initW p).u < 2^63) : ((initW p).u : Int) = 2^62 - p := by
  unfold initW sub at *; simp only at *; omega
def runU (u : Nat) : List (Nat × Nat) → Nat | [] => u | x :: l => runU (sub (add u x.1) x.2) l
/-- the text of runU over any step, so that no kernel computes with 2^64 -/
def runF (f : Nat → Nat × Nat → Nat) (u : Nat) : List (Nat × Nat) → Nat | [] => u | x :: l => runF f (f u x) l
theorem runU_cons (u x l) : runU u (x :: l) = runU (sub (add u x.1) x.2) l := by
  rw [show runU = runF fun u x => sub (add u x.1) x.2 by delta runU runF; rfl, runF]
theorem runU_mod : ∀ (l : List (Nat × Nat)) u, (∀ x ∈ l, x.1 < 2^51 ∧ x.2 < 2^51) →
    (runU u l + (l.map (·.2)).sum) % 2^64 = (u + (l.map (·.1)).sum) % 2^64 ∧
    (l.map (·.1)).sum ≤ l.length * (2^51 - 1) ∧ (l.map (·.2)).sum ≤ l.length * (2^51 - 1)
  | [], _, _ => by simp [show ∀ u, runU u [] = u from fun _ => rfl]
  | x :: l, u, h => by
    have := runU_mod l (sub (add u x.1) x.2) fun y m => h y (.tail _ m)
    have := h x (.head _)
    have e : sub (add u x.1) x.2 % 2^64 = (u + x.1 + (2^64 - x.2)) % 2^64 := by unfold sub add; omega
    rw [runU_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.length_cons]
    generalize sub (add u x.1) x.2 = w at *
    generalize runU w l = r at *
    omega
/-- u: with no range check on the running sum, at most 4096 actions with values in range still balance exactly -/
theorem u_idle {p : Int} (a : -2^51 < p) (b : p < 2^51) {l : List (Nat × Nat)} (n : l.length ≤ 4096)
    (h : ∀ x ∈ l, x.1 < 2^51 ∧ x.2 < 2^51) (e : runU (initW p).u l = 2^62) :
    ((l.map (·.1)).sum : Nat) - ((l.map (·.2)).sum : Nat) = p := by
  have := runU_mod l (initW p).u h
  rw [e, init_eq a b] at this
  simp only [initSt] at this
  omega
/-! ## examples -/
open SanityChains
open Tm (a)
def T2 := acct 2 [a 1, a 12] 35          -- 2-of-2, one member corrupt
def t2 := mint T2 500 5
def TB := acct 257 [a 1, a 12] 36
def tb := mint TB 500 6
def lvs : List Tm := [v1, v2, q1, a1, t2, tb].map (·.lam 7)
def P0 : Pub := ⟨0, 16, 0, noteTree 3 (lvs.getD · emptyT) 0, a 95⟩
def cellsW (tam : Nat → St → St) : Nat → St → List Act → List Cell
  | i, st, x :: y :: l =>
    let c : Cell := { a0 := x, a1 := y, stIn := st, saltIn := a (500 + i), saltOut := a (501 + i),
                      lkIn := if i = 0 then z else lkW (a (500 + i)) st }
    let o := outW E0 i c
    { c with lkOut := if l = [] then z else lkW (a (501 + i)) o } :: cellsW tam (i+1) (tam (i+1) o) l
  | _, _, _ => []
def acc (W : Sw) (log : Log) (P : Pub) (l : List Act) (tam : Nat → St → St := fun _ s => s) : Bool :=
  decide (CellsOKw W (env log) P (l.length / 2) 0 (cellsW tam 0 (tam 0 (initW P.pub))
    (l.map fun x => { x with pos := lvs.idxOf (x.o.lam 7), msg := msgW P.sh x.sc })))
/-- accepted with the switch off, refused with all on -/
def Atk (W : Sw) (log : Log) (P : Pub) (l : List Act) (tam : Nat → St → St := fun _ s => s) : Bool :=
  acc W log P l tam && !acc {} log P l tam
def kA := some (a 2, 0)
def k1 := some (a 1, 0)
def r (hi : Nat) := sc 0 hi 64 16
def own (s : Sc) (x y : Nat) := [ac a1 x A s true kA, ac (dummy A 1) y A s false none]
def pad (o : Opening) (s : Sc) (k : Nat) (row : Option (Tm × Nat) := none) := ac (dummy o k) 0 A s false row

theorem sane : (acc {} [] P0 (own (r 1) 400 300) && acc {} [] { P0 with pub := -50 } (own (r 1) 400 350) &&
    acc {} [(a 12, msgW (a 95) (r 3))] P0 [ac t2 500 A (r 3) true k1, pad T2 (r 3) 1, pad T2 (r 3) 2 (some (a 12, 1)), pad T2 (r 3) 3])
    = true := by decide +kernel
/-- 700 in, 10^6 + 700 out -/
theorem neg_v' : Atk { v' := false } [] P0 (own (r 1) 1000700 (2^64 - 1000000)) = true := by decide +kernel
theorem neg_init_u : Atk { init := false } [] P0 (own (r 1) 9700 0) (fun _ s => { s with u := s.u + 9000 }) = true := by decide +kernel
/-- theft of v1 with an empty log -/
theorem neg_init_open : Atk { init := false } [] P0 [ac v1 1000 A (r 1) false none, pad V (r 1) 1]
    (fun _ s => { s with opn := 1, sc := r 1, pol := V.pol 7 }) = true := by decide +kernel
theorem neg_lopn : Atk { lopn := false } [] P0 [ac v1 1000 A (r 3) true none, pad V (r 3) 1, pad V (r 3) 2, pad V (r 3) 3]
    (fun i s => if i = 1 then { s with opn := 257, need := 0 } else s) = true := by decide +kernel
/-- 2-of-2 with one key, 3 cells: (need, last) = (1,1) ~ (257,0) -> (256,1) ~ (0,2) -/
theorem neg_lneed : Atk { lneed := false } [] P0
    [ac t2 500 A (r 5) true k1, pad T2 (r 5) 1, pad T2 (r 5) 2 k1, pad T2 (r 5) 3, pad T2 (r 5) 4, pad T2 (r 5) 5]
    (fun i s => if i = 1 then { s with need := 257, last := 0 } else if i = 2 then { s with need := 0, last := 2 } else s)
    = true := by decide +kernel
/-- V signed [0,2]; the link opens to (lo - 4096, hi + 1) and action 3 spends v2 -/
theorem neg_llo : Atk { llo := false } [(a 11, msgW (a 95) (r 2))] P0
    [ac v1 1000 V (r 2) true (some (a 11, 0)), pad V (r 2) 1, pad V (r 2) 2, ac v2 900 A (r 2) false none]
    (fun i s => if i = 1 then { s with sc := sc (2^64 - 4096) 3 64 16 } else s) = true := by decide +kernel
/-- only an ill-formed policy (t = 257) is hit: one row -/
theorem neg_t : Atk { t := false } [] P0 [ac tb 500 A (r 3) true k1, pad TB (r 3) 1, pad TB (r 3) 2, pad TB (r 3) 3]
    (fun i s => if i = 1 then { s with need := 0, last := 2 } else s) = true := by decide +kernel
/-- the relation breaks; no harm is shown, since the native checks bound h -/
theorem neg_h : Atk { h := false } [] { P0 with h := 2^64 - 8 } (own (r 1) 700 0) = true := by decide +kernel
/-- Words with the top bit set, which a comparison by the sign of b - a would let through, are refused with the range check off:
    cap = 2^63 + 15 over an output of 0, last = 1 + 2^63 for a 2-of-2 with one key, phi = 2^64 - 8. -/
theorem top_bit_refused : acc { cap := false } [] P0 (own (sc 0 1 64 (2^63 + 15)) 0 700) = false ∧
    acc { llast := false } [] P0 [ac t2 500 A (r 3) true k1, pad T2 (r 3) 1, pad T2 (r 3) 2 k1, pad T2 (r 3) 3]
      (fun i s => if i = 1 then { s with last := 1 + 2^63 } else s) = false ∧
    acc { phi := false } [] { P0 with phi := 2^64 - 8 } (own (r 1) 700 0) = false := by decide +kernel
end ShieldedLedgerModel.Word
