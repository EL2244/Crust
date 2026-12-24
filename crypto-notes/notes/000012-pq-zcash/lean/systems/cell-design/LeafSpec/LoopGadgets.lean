import LeafSpec.MatrixBuilder
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Leaf
open TowerField RowChecker
theorem D.nat_eq (x : Dg) : x.nat = x.a.toNat + 2 ^ 64 * x.b.toNat + 2 ^ 128 * x.c.toNat + 2 ^ 192 * x.d.toNat := by
  simp only [D.nat, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)]; simp only [Nat.shiftLeft_eq]; ring
theorem kmul_pow (x : K) (n : Nat) (hn : n < 64) (h : x.toNat < 2 ^ (64 - n)) : kmul x (.twoPow 64 n) = x <<< n := by
  induction n with
  | zero => exact (kmul_one x).trans (by simp)
  | succ n ih =>
    have t : ∀ n < 63, BitVec.twoPow 64 (n + 1) = xt (.twoPow 64 n) := by decide +kernel
    have u : ∀ a, kmul x (xt a) = xt (kmul x a) := fun a => iK_inj (by
      have := io_xt _ k2 (root_adj fK dvd_rfl); rw [iK_mul]; unfold iK; rw [this, this, io_mul _ k2 (root_adj fK dvd_rfl)]; ring)
    rw [t n (by omega), u, ih (by omega) (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))), xt]
    have : (x <<< n).getLsbD 63 = false := by
      rw [BitVec.getLsbD_shiftLeft, ← BitVec.testBit_toNat, Nat.testBit_lt_two_pow (by rwa [show 63 - n = 64 - (n + 1) by omega])]; simp
    rw [this, BitVec.shiftLeft_add]; simp
theorem mask_lt (x : K) (n : Nat) (m : K) (hm : ∀ i < 64, n ≤ i → m.getLsbD i) (h : x &&& m = 0) : x.toNat < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit; intro i hi; rw [BitVec.testBit_toNat]
  by_cases a : i < 64
  · have := congrArg (·.getLsbD i) h; simpa [hm i a hi] using this
  · exact BitVec.getLsbD_of_ge _ _ (by omega)
variable [X : Ctx]
structure Bit where
  v : Kv
  b : Wv → Bool
  h : ∀ w, V w → v.e w = bitK (b w)
def asBit (v : Kv) : G Bit fun r _ => r.v = v := do
  let ⟨h⟩ ← enf v v v; pure ⟨⟨v, fun w => v.e w == 1, by sp; rcases (kmul_idem _).1 h with e | e <;> rw [e] <;> rfl⟩, fun _ _ => rfl⟩
def bit : M Bit := do let v ← nw; let ⟨b, _⟩ ← asBit v; pure b
def bz : Bit := ⟨ck 0, fun _ => false, fun _ _ => e_ck ..⟩
instance : Inhabited Bit := ⟨bz⟩
def Bit.not (a : Bit) : Bit := ⟨a.v ^^^ ck 1, fun w => !a.b w, fun w hw => by rw [e_xor, e_ck, a.h w hw]; cases a.b w <;> rfl⟩
def Bit.xor (a b : Bit) : Bit := ⟨a.v ^^^ b.v, fun w => a.b w ^^ b.b w, fun w hw => by rw [e_xor, a.h w hw, b.h w hw]; cases a.b w <;> cases b.b w <;> rfl⟩
@[simp] theorem not_b (a : Bit) (w) : a.not.b w = !a.b w := rfl
@[simp] theorem xor_b (a b : Bit) (w) : (a.xor b).b w = (a.b w ^^ b.b w) := rfl
@[simp] theorem bz_b (w) : bz.b w = false := rfl
def gate (b : Bit) (x : Kv) : G Kv fun r w => r.e w = if b.b w then x.e w else 0 := do
  let ⟨r, h⟩ ← mulk b.v x; pure ⟨r, by sp; rw [h, b.h w hw]; cases b.b w <;> simp [bitK]⟩
def gateIs (b : Bit) (x y : Kv) : C fun w => y.e w = if b.b w then x.e w else 0 := do
  let ⟨h⟩ ← enf b.v x y; pure ⟨by sp; rw [← h, b.h w hw]; cases b.b w <;> simp [bitK]⟩
def andB (a b : Bit) : G Bit fun r w => r.b w = (a.b w && b.b w) := do
  let ⟨r, h⟩ ← gate a b.v; pure ⟨⟨r, fun w => a.b w && b.b w, by sp; rw [h, b.h w hw]; cases a.b w <;> rfl⟩, fun _ _ => rfl⟩
def eqIf (g : Bit) (x y : Kv) : C fun w => g.b w → x.e w = y.e w := do
  let ⟨h⟩ ← gateIs g (x ^^^ y) (ck 0); pure ⟨by sp; intro a; simpa [a, xz] using h.symm⟩
def nand (a b : Bit) : C fun w => a.b w → b.b w = false := do
  let ⟨h⟩ ← eqIf a b.v (ck 0); pure ⟨by sp; intro x; have := h x; rw [b.h w hw, e_ck] at this; revert this; cases b.b w <;> decide⟩
def imp (a b : Bit) : C fun w => a.b w → b.b w := do let ⟨h⟩ ← nand a b.not; pure ⟨by sp; simpa using h⟩
def isB (a : Bit) (c : Bool) : C fun w => a.b w = c := do
  let ⟨h⟩ ← eqk a.v (ck (bitK c)); pure ⟨by sp; rw [a.h w hw, e_ck] at h; revert h; cases a.b w <;> cases c <;> decide⟩
def eqIfD (g : Bit) (x y : D Kv) : C fun w => g.b w → x.e w = y.e w := do
  let ⟨a⟩ ← eqIf g x.a y.a; let ⟨b⟩ ← eqIf g x.b y.b; let ⟨c⟩ ← eqIf g x.c y.c; let ⟨d⟩ ← eqIf g x.d y.d
  pure ⟨by sp; intro e; exact D.ext (a e) (b e) (c e) (d e)⟩
def selk (b : Bit) (x y : Kv) : G Kv fun r w => r.e w = if b.b w then y.e w else x.e w := do
  let ⟨m, h⟩ ← gate b (x ^^^ y); pure ⟨m ^^^ x, by sp; rw [e_xor, h]; cases b.b w <;> simp; kf; ring_nf; simp [k2]⟩
def seld (g : Bit) (x y : D Kv) : G (D Kv) fun r w => r.e w = if g.b w then y.e w else x.e w := do
  let ⟨a, ha⟩ ← selk g x.a y.a; let ⟨b, hb⟩ ← selk g x.b y.b; let ⟨c, hc⟩ ← selk g x.c y.c; let ⟨d, hd⟩ ← selk g x.d y.d
  pure ⟨⟨a, b, c, d⟩, by sp; simp only [D.e, ha, hb, hc, hd]; cases g.b w <;> rfl⟩
def andc (x : Kv) (m : K) : G Kv fun r w => r.e w = x.e w &&& m := do let ⟨r, h⟩ ← alu x (ck m) (ck 0); pure ⟨r.2.2, by sp; simpa using h.1⟩
def below (x : Kv) (n : Nat) : C fun w => (x.e w).toNat < 2 ^ n := do
  let ⟨e, he⟩ ← andc x (BitVec.allOnes 64 <<< n); let ⟨h⟩ ← eqk e (ck 0)
  pure ⟨by sp; exact mask_lt _ n (BitVec.allOnes 64 <<< n) (fun i a b => by rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]; simp; omega) (by rw [← he, h, e_ck])⟩
def zi (x : Kv) (w : Wv) : Int := (x.e w).toNat
def add (x y : Kv) : G Kv fun r w => zi r w = (zi x w + zi y w) % 2 ^ 64 := do
  let ⟨r, h⟩ ← alu x y (ck 0); pure ⟨r.1, by sp; have := (h.2 false (e_ck ..)).1; simp only [zi, Bool.toNat_false] at *; omega⟩
def carry (x y : Kv) (c : Bit) : G (Kv × Bit) fun r w => zi r.1 w = (zi x w - zi y w - 1 + (c.b w).toNat) % 2 ^ 64 ∧ (r.2.b w = true ↔ zi x w + (c.b w).toNat > zi y w) := do
  let ⟨r, h⟩ ← alu x (y ^^^ ck (.allOnes 64)) c.v
  pure ⟨(r.1, ⟨r.2.1, _, fun w hw => ((h w hw).2 _ (c.h w hw)).2⟩), by
    sp; have := (h.2 _ (c.h w hw)).1; have := (y.e w).isLt
    simp only [zi, e_xor, e_ck, BitVec.xor_allOnes, BitVec.toNat_not, decide_eq_true_eq] at *; omega⟩
def b1 : Bit := ⟨ck 1, fun _ => true, fun _ _ => e_ck ..⟩
def sub (x y : Kv) : G Kv fun r w => zi r w = (zi x w - zi y w) % 2 ^ 64 := do
  let ⟨r, h⟩ ← carry x y b1; pure ⟨r.1, by sp; have := h.1; simp only [b1, Bool.toNat_true] at this; omega⟩
def lt (x y : Kv) : G Bit fun r w => r.b w = decide (x.e w < y.e w) := do
  let ⟨r, h⟩ ← carry x y b1
  pure ⟨r.2.not, by sp; have := h.2; simp only [b1, Bool.toNat_true, zi, not_b, BitVec.lt_def] at *; revert this; cases r.2.b w <;> simp <;> omega⟩
def upd {α} (g : Nat → α) (n : Nat) (a : α) : Nat → α := fun i => if i = n then a else g i
/-- a loop with an invariant on the state and a record of every state -/
def trace {α} (R : Nat → α → α → Wv → Prop) (a : α) (f : ∀ i, (x : α) → G α (R i x)) : (n : Nat) → G (Nat → α) fun g w => g 0 = a ∧ ∀ i < n, R i (g i) (g (i + 1)) w
  | 0 => pure ⟨fun _ => a, fun _ _ => ⟨rfl, by simp⟩⟩
  | n+1 => do
    let ⟨g, hg⟩ ← trace R a f n; let ⟨y, hy⟩ ← f n (g n)
    pure ⟨upd g (n + 1) y, by
      sp; refine ⟨hg.1, fun i hi => ?_⟩; unfold upd; rw [if_neg (by omega)]
      split
      · next e => obtain rfl : i = n := by omega
                  exact hy
      · exact hg.2 i (by omega)⟩
def each {α} [Inhabited α] (R : Nat → α → Wv → Prop) (f : ∀ i, G α (R i)) (n : Nat) : G (Nat → α) fun g w => ∀ i < n, R i (g i) w := do
  let ⟨g, h⟩ ← trace (fun i _ y => R i y) default (fun i _ => f i) n; pure ⟨fun i => g (i + 1), by sp; exact h.2⟩
def many {α} [Inhabited α] (f : M α) (n : Nat) : M (Nat → α) := do
  let ⟨g, _⟩ ← each (fun _ _ _ => True) (fun _ => do let a ← f; pure ⟨a, fun _ _ => trivial⟩) n; pure g
def allC (R : Nat → Wv → Prop) (f : ∀ i, C (R i)) (n : Nat) : C fun w => ∀ i < n, R i w := do
  let ⟨_, h⟩ ← each (α := Unit) (fun i _ => R i) (fun i => do let ⟨h⟩ ← f i; pure ⟨(), h⟩) n; pure ⟨h⟩
def fold {α} (I : Nat → α → Wv → Prop) (a : α) (f : ∀ i, (x : α) → G α fun y w => I i x w → I (i + 1) y w) : (n : Nat) → G α fun y w => I 0 a w → I n y w
  | 0 => pure ⟨a, fun _ _ h => h⟩
  | n+1 => do let ⟨x, hx⟩ ← fold I a f n; let ⟨y, hy⟩ ← f n x; pure ⟨y, by sp; exact fun h => hy (hx h)⟩
abbrev D3 := D Kv × D Kv × D Kv
/-- bits lo.. of b placed at sh, sh + e, .. -/
def pw (b : Nat → Bit) (lo sh e : Nat) : Nat → Kv
  | 0 => ck 0
  | n+1 => pw b lo sh e n ^^^ (b (lo + n)).v.sc (.twoPow 64 (sh + e * n))
theorem pw_bit {w} (hw : V w) (b lo sh n i) : ((pw b lo sh 1 n).e w).getLsbD i = (decide (i < 64 ∧ sh ≤ i ∧ i < sh + n) && (b (lo + (i - sh))).b w) := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    rw [pw, e_xor, e_sc, BitVec.getLsbD_xor, ih, (b _).h w hw]
    by_cases e : i = sh + n
    · subst e; rw [Nat.add_sub_cancel_left]; cases (b (lo + n)).b w <;> simp [bitK]
    · have : (i < 64 ∧ sh ≤ i ∧ i < sh + (n + 1)) ↔ (i < 64 ∧ sh ≤ i ∧ i < sh + n) := by omega
      cases (b (lo + n)).b w <;> simp [bitK, this, Ne.symm e]
/-- the bits lo..hi of a word whose other bits are zero -/
def wbits (x : Kv) (lo hi : Nat) : G (Nat → Bit) fun b w => ∀ t < 64, (b t).b w = (x.e w).getLsbD t ∧ (t < lo ∨ hi ≤ t → (b t).b w = false) := do
  let g ← many bit (hi - lo); let ⟨h⟩ ← eqk (pw g 0 lo 1 (hi - lo)) x
  pure ⟨fun t => if lo ≤ t ∧ t < hi then g (t - lo) else bz, by
    sp; intro t ht; rw [← h, pw_bit hw]; split
    · exact ⟨by simp; omega, by omega⟩
    · simp; omega⟩
end Leaf
