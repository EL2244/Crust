import FlatLedger.SlhVerifyRows
import Forms.Sha256Bits
import Mathlib.Data.BitVec
/-! Rows for the compression of SHA-256, against FIPS 180-4 (note 000014). -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace FlatLedger.Gate.ShaRows
abbrev W := BitVec 32

open Standards.Fips180 (SHA256.Sigma0 SHA256.Sigma1 SHA256.σ0 SHA256.σ1 SHA256.K SHA256.processBlock Ch Maj)
@[ext] structure St where
  (a b c d e f g h : W)
deriving DecidableEq
def St.vec (s : St) : Vector W 8 := #v[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]
def St.of (H : Vector W 8) : St := ⟨H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]⟩
/-- The block is m 0 .. m 15. -/
def compress (cv : St) (m : ℕ → W) : St := .of (SHA256.processBlock cv.vec (.ofFn fun t => m t))

/-! ### The compression in the steps that the rows take (compress_eq) -/
abbrev S0 := SHA256.Sigma0
abbrev S1 := SHA256.Sigma1
abbrev s0 := SHA256.σ0
abbrev s1 := SHA256.σ1
@[irreducible] def K (t : ℕ) : W := SHA256.K.toArray.getD t 0
def sched (m : ℕ → W) (t : ℕ) : W :=
  if t < 16 then m t else s1 (sched m (t - 2)) + sched m (t - 7) + s0 (sched m (t - 15)) + sched m (t - 16)
def T1 (s : St) (z : W) : W := s.h + S1 s.e + Ch s.e s.f s.g + z
/-- One round; z = W_t + K_t. -/
def rnd (s : St) (z : W) : St := ⟨T1 s z + (S0 s.a + Maj s.a s.b s.c), s.a, s.b, s.c, s.d + T1 s z, s.e, s.f, s.g⟩
def iter (s : St) (z : ℕ → W) : ℕ → St
  | 0 => s
  | t+1 => rnd (iter s z t) (z t)
def feed (h s : St) : St := ⟨h.a + s.a, h.b + s.b, h.c + s.c, h.d + s.d, h.e + s.e, h.f + s.f, h.g + s.g, h.h + s.h⟩
def St.eight (s : St) : Agree.Sha2.Eight := (s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h)
open Standards.Fips180 in
theorem compress_eq (cv : St) (m : ℕ → W) : compress cv m = feed cv (iter cv (fun t => sched m t + K t) 64) := by
  have it (n) : (iter cv (fun t => sched m t + K t) n).eight = (List.range n).foldl
      (fun s t => SHA256.round (SHA256.K.toArray.getD t 0) (sched m t) s) cv.eight := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ← ih, iter, K]
      simp only [List.foldl, SHA256.round, rnd, T1, St.eight, add_comm (sched m n), ← add_assoc]
  rw [compress, show cv.vec = cv.eight.vec from rfl, Agree.Sha2.processBlock_vec _ _ (sched m)
    (fun t ht => by rw [sched, if_pos ht, Vector.getElem_ofFn]) fun t h _ => by rw [sched, if_neg (by omega)], ← it]
  rfl

/-! ### Gadgets -/
def mj (a b c : W) : W := a ^^^ ((a ^^^ b) &&& (a ^^^ c))
def cs (a b c : W) : W × W := (a ^^^ b ^^^ c, mj a b c <<< 1)
def τ (a b c : W) : Prop := (cs a b c).1 = ~~~(cs a b c).2
def τ3 (s x y η : W) : Prop := τ (cs x y (~~~s)).1 (cs x y (~~~s)).2 η
def τ4 (s x y z w : W) : Prop := τ (cs (cs x y z).1 w (~~~s)).1 (cs x y z).2 (cs (cs x y z).1 w (~~~s)).2
theorem cs_nat (a b c : W) : a.toNat + b.toNat + c.toNat = (a ^^^ b ^^^ c).toNat + 2 * (mj a b c).toNat := by
  have : ∀ n, val n (bits a.toNat) + val n (bits b.toNat) + val n (bits c.toNat) =
      val n (bits (a ^^^ b ^^^ c).toNat) + 2 * val n (bits (mj a b c).toNat) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      have e : (bits a.toNat n).val + (bits b.toNat n).val + (bits c.toNat n).val =
          (bits (a ^^^ b ^^^ c).toNat n).val + 2 * (bits (mj a b c).toNat n).val := by
        simp only [bits, mj, BitVec.toNat_xor, BitVec.toNat_and, Nat.testBit_xor, Nat.testBit_and]
        cases a.toNat.testBit n <;> cases b.toNat.testBit n <;> cases c.toNat.testBit n <;> decide
      have e' := congrArg (· * 2 ^ n) e
      simp only [val_succ]
      simp only [add_mul] at e'
      linarith
  have t := this 32
  simp only [val_bits_lt (BitVec.isLt _)] at t
  exact t
theorem cs_sum (a b c : W) : (cs a b c).1 + (cs a b c).2 = a + b + c := by
  apply BitVec.eq_of_toNat_eq
  have := cs_nat a b c
  simp only [cs, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega
theorem nt (x : W) : ~~~x = -x - 1 := by
  rw [BitVec.neg_eq_not_add]; exact (add_sub_cancel_right _ _).symm
theorem τ_iff (a b c : W) : τ a b c ↔ a + b + c = -1 := by
  rw [τ, nt, ← cs_sum]
  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
theorem τ2_iff (s x y : W) : τ x y (~~~s) ↔ s = x + y := by
  rw [τ_iff, nt]; exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
theorem τ3_iff (s x y η : W) : τ3 s x y η ↔ s = x + y + η := by
  rw [τ3, τ_iff, cs_sum, nt]; exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
theorem τ4_iff (s x y z w : W) : τ4 s x y z w ↔ s = x + y + z + w := by
  have a := cs_sum x y z; have b := cs_sum (cs x y z).1 w (~~~s); have c := nt s
  rw [τ4, τ_iff]
  exact ⟨fun h => by linear_combination a + b + c - h, fun h => by linear_combination a + b + c - h⟩

def mjb (a b c : Bool) : Bool := a ^^ ((a ^^ b) && (a ^^ c))
/-- Carries of the symbol [a + b + t0]: at positions in C the committed bit k is read. -/
def tt (C : ℕ → Bool) (a b : W) (t0 : Bool) (k : ℕ → Bool) : ℕ → Bool
  | 0 => t0
  | i+1 => if C (i + 1) then k (i + 1) else mjb (b.getLsbD i) (a.getLsbD i) (tt C a b t0 k i)
def SymEq (C : ℕ → Bool) (a b : W) (t0 : Bool) (k : ℕ → Bool) : Prop :=
  ∀ i, C (i + 1) = true → k (i + 1) = mjb (b.getLsbD i) (a.getLsbD i) (tt C a b t0 k i)
/-- The symbol, its committed bits equated, has value s. -/
def Sym (C : ℕ → Bool) (a b : W) (t0 : Bool) (s : W) : Prop :=
  ∃ k, SymEq C a b t0 k ∧ ∀ i < 32, s.getLsbD i = (a.getLsbD i ^^ (b.getLsbD i ^^ tt C a b t0 k i))
def C3 (i : ℕ) : Bool := decide (i % 3 = 0 ∧ 3 ≤ i ∧ i ≤ 30)
def C4 (i : ℕ) : Bool := decide (i % 3 = 1 ∧ 4 ≤ i ∧ i ≤ 28)
theorem mjb_carry (a b : W) (t0 : Bool) (i : ℕ) :
    mjb (b.getLsbD i) (a.getLsbD i) (BitVec.carry i a b t0) = BitVec.carry (i + 1) a b t0 := by
  rw [BitVec.carry_succ]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b t0 <;> rfl
theorem tt_true {C a b t0 k} (h : ∀ i, C (i + 1) = true → k (i + 1) = BitVec.carry (i + 1) a b t0) (i : ℕ) :
    tt C a b t0 k i = BitVec.carry i a b t0 := by
  induction i with
  | zero => exact BitVec.carry_zero.symm
  | succ i ih => rw [tt]; split_ifs with c; exacts [h i c, by rw [ih, mjb_carry]]
/-- The committed bits are the true carries, and only they pass. -/
theorem symEq_iff (C a b t0 k) : SymEq C a b t0 k ↔ ∀ i, C (i + 1) = true → k (i + 1) = BitVec.carry (i + 1) a b t0 := by
  refine ⟨fun h => ?_, fun h i c => by rw [tt_true h, mjb_carry, h i c]⟩
  have : ∀ i, tt C a b t0 k i = BitVec.carry i a b t0 := by
    intro i; induction i with
    | zero => exact BitVec.carry_zero.symm
    | succ i ih => rw [tt]; split_ifs with c; exacts [by rw [h i c, ih, mjb_carry], by rw [ih, mjb_carry]]
  intro i c; rw [h i c, this, mjb_carry]
theorem sym_iff (C a b t0 s) : Sym C a b t0 s ↔ s = a + b + (if t0 then 1 else 0) := by
  have e : (if t0 then 1 else 0 : W) = (BitVec.ofBool t0).setWidth 32 := by cases t0 <;> rfl
  rw [e]
  constructor
  · rintro ⟨k, h, v⟩
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    rw [v i hi, tt_true ((symEq_iff _ _ _ _ _).mp h), BitVec.getLsbD_add_add_bool hi]
  · rintro rfl
    refine ⟨fun i => BitVec.carry i a b t0, (symEq_iff _ _ _ _ _).mpr fun _ _ => rfl, fun i hi => ?_⟩
    rw [tt_true fun _ _ => rfl, BitVec.getLsbD_add_add_bool hi]
/-- Depth 2 for three carries. -/
theorem depth_two {R : Type} [CommRing R] (b1 b2 p1 p2 t1 : R) :
    b2 + p2 * (b2 + (b1 + p1 * (b1 + t1))) = b2 + p2 * (b2 + b1) + (p2 * p1) * (b1 + t1) := by ring

/-! ### Rows -/
/-- d, T, e' in round j of a row. -/
def Link (j : ℕ) (d T e' : W) : Prop :=
  if j = 0 then Sym C3 e' (~~~T) true d else if j = 9 then Sym C3 d T false e' else τ d T (~~~e')
/-- Round j of a row R or P; the six shifts say that the same bits are read. -/
def Round (j : ℕ) (s : St) (X T z : W) (s' : St) : Prop :=
  τ3 T X (S1 s.e) (Ch s.e s.f s.g) ∧ τ3 s'.a T (S0 s.a) (Maj s.a s.b s.c) ∧ Link j s.d T s'.e ∧ Sym C3 X (~~~s.h) true z ∧
    s'.b = s.a ∧ s'.c = s.b ∧ s'.d = s.c ∧ s'.f = s.e ∧ s'.g = s.f ∧ s'.h = s.g
theorem link_iff (j d T e') : Link j d T e' ↔ e' = d + T := by
  unfold Link; split_ifs
  · rw [sym_iff, nt, if_pos rfl]; exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  · rw [sym_iff, if_neg (by simp), add_zero]
  · exact τ2_iff _ _ _
theorem round_iff (j s X T z s') : Round j s X T z s' ↔ X = s.h + z ∧ T = T1 s z ∧ s' = rnd s z := by
  simp only [Round, τ3_iff, link_iff, sym_iff, nt s.h, if_true, St.ext_iff, rnd, T1]
  constructor
  · rintro ⟨a, b, c, d, e1, e2, e3, e4, e5, e6⟩
    exact ⟨by linear_combination -d, by linear_combination a - d, by linear_combination b + a - d, e1, e2, e3,
      by linear_combination c + a - d, e4, e5, e6⟩
  · rintro ⟨a, b, c, e1, e2, e3, d, e4, e5, e6⟩
    exact ⟨by linear_combination b - a, by linear_combination c - b, by linear_combination d - b,
      by linear_combination -a, e1, e2, e3, e4, e5, e6⟩
/-- A row R (n = 10) or the rounds of P (n = 4). -/
def RRow (n : ℕ) (s : St) (z : ℕ → W) (s' : St) : Prop :=
  ∃ (st : ℕ → St) (X T : ℕ → W), st 0 = s ∧ st n = s' ∧ ∀ j < n, Round j (st j) (X j) (T j) (z j) (st (j + 1))
theorem rrow_iff (n s z s') : RRow n s z s' ↔ s' = iter s z n := by
  simp only [RRow, round_iff]
  constructor
  · rintro ⟨st, X, T, rfl, rfl, h⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [(h n n.lt_succ_self).2.2, iter, ← ih fun j hj => h j (by omega)]
  · rintro rfl
    exact ⟨iter s z, _, _, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
def Word (w : ℕ → W) (t : ℕ) : Prop := τ4 (w t) (s1 (w (t - 2))) (w (t - 7)) (s0 (w (t - 15))) (w (t - 16))
/-- Rows S_1 (words 0-39) and S_2 (words 24-63), with copies, block ties and Z. -/
def SEqs (m z w w' : ℕ → W) : Prop :=
  (∀ t < 16, w t = m t) ∧ (∀ t, 16 ≤ t → t < 40 → Word w t) ∧ (∀ t, 40 ≤ t → t < 64 → Word w' t) ∧
    (∀ t, 24 ≤ t → t < 40 → w' t = w t) ∧ (∀ t < 34, Sym C4 (w t) (K t) false (z t)) ∧
    ∀ t, 34 ≤ t → t < 64 → Sym C4 (w' t) (K t) false (z t)
def SRows (m z : ℕ → W) : Prop := ∃ w w', SEqs m z w w'
theorem seqs_iff (m z w w') : SEqs m z w w' ↔ (∀ t < 40, w t = sched m t) ∧ (∀ t, 24 ≤ t → t < 64 → w' t = sched m t) ∧
    ∀ t < 64, z t = sched m t + K t := by
  simp only [SEqs, Word, τ4_iff, sym_iff, Bool.false_eq_true, if_false, add_zero]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have a : ∀ t < 40, w t = sched m t := by
      intro t; induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht; rw [sched]; split_ifs with c
        · exact h0 t c
        · rw [h1 t (by omega) ht, ih _ (by omega) (by omega), ih (t - 7) (by omega) (by omega),
            ih (t - 15) (by omega) (by omega), ih (t - 16) (by omega) (by omega)]
    have b : ∀ t, 24 ≤ t → t < 64 → w' t = sched m t := by
      intro t; induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro h ht
        by_cases c : t < 40
        · rw [h3 t h c, a t c]
        · rw [sched, if_neg (by omega), h2 t (by omega) ht, ih _ (by omega) (by omega) (by omega),
            ih (t - 7) (by omega) (by omega) (by omega), ih (t - 15) (by omega) (by omega) (by omega),
            ih (t - 16) (by omega) (by omega) (by omega)]
    refine ⟨a, b, fun t ht => ?_⟩
    by_cases c : t < 34
    · rw [h4 t c, a t (by omega)]
    · rw [h5 t (by omega) ht, b t (by omega) ht]
  · rintro ⟨a, b, c⟩
    refine ⟨fun t h => by rw [a t (by omega), sched, if_pos h], fun t h h' => ?_, fun t h h' => ?_,
      fun t h h' => by rw [a t h', b t h (by omega)], fun t h => by rw [c t (by omega), a t (by omega)],
      fun t h h' => by rw [c t h', b t (by omega) h']⟩
    · rw [a t h', a _ (by omega), a (t - 7) (by omega), a (t - 15) (by omega), a (t - 16) (by omega), sched, if_neg (by omega)]
    · rw [b t (by omega) h', b _ (by omega) (by omega), b (t - 7) (by omega) (by omega), b (t - 15) (by omega) (by omega),
        b (t - 16) (by omega) (by omega), sched, if_neg (by omega)]
theorem srows_iff (m z) : SRows m z ↔ ∀ t < 64, z t = sched m t + K t := by
  simp only [SRows, seqs_iff]
  exact ⟨fun ⟨_, _, h⟩ => h.2.2, fun h => ⟨sched m, sched m, fun _ _ => rfl, fun _ _ _ => rfl, h⟩⟩
theorem iter_add (s z a b) : iter s z (a + b) = iter (iter s z a) (fun j => z (a + j)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← add_assoc, iter, ih, iter]
theorem iter_congr (s) {z z' : ℕ → W} {n} (h : ∀ t < n, z t = z' t) : iter s z n = iter s z' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, iter, ih fun t ht => h t (by omega), h n n.lt_succ_self]
/-- Six rows R, rounds 4-63. -/
def Six (p : St) (z : ℕ → W) (fin : St) : Prop :=
  ∃ st : ℕ → St, st 0 = p ∧ st 6 = fin ∧ ∀ r < 6, RRow 10 (st r) (fun j => z (4 + (10 * r + j))) (st (r + 1))
theorem six_iff (p z fin) : Six p z fin ↔ fin = iter p (fun j => z (4 + j)) 60 := by
  have step : ∀ r, iter p (fun j => z (4 + j)) (10 * (r + 1)) =
      iter (iter p (fun j => z (4 + j)) (10 * r)) (fun j => z (4 + (10 * r + j))) 10 := fun r => iter_add _ _ (10 * r) 10
  simp only [Six, rrow_iff]
  constructor
  · rintro ⟨st, rfl, rfl, h⟩
    have : ∀ r ≤ 6, st r = iter (st 0) (fun j => z (4 + j)) (10 * r) := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih => intro hr; rw [h r hr, step, ← ih (by omega)]
    exact this 6 le_rfl
  · rintro rfl
    exact ⟨fun r => iter p (fun j => z (4 + j)) (10 * r), rfl, rfl, fun r _ => step r⟩
def Feed (cv fin out : St) : Prop :=
  τ cv.a fin.a (~~~out.a) ∧ τ cv.b fin.b (~~~out.b) ∧ τ cv.c fin.c (~~~out.c) ∧ τ cv.d fin.d (~~~out.d) ∧
  τ cv.e fin.e (~~~out.e) ∧ τ cv.f fin.f (~~~out.f) ∧ τ cv.g fin.g (~~~out.g) ∧ τ cv.h fin.h (~~~out.h)
theorem feed_iff (cv fin out) : Feed cv fin out ↔ out = feed cv fin := by simp only [Feed, τ2_iff, St.ext_iff, feed]
/-- A call: P, six R, S_1, S_2. -/
def CallRows (cv : St) (m : ℕ → W) (out : St) : Prop :=
  ∃ z p fin, SRows m z ∧ RRow 4 cv z p ∧ Six p z fin ∧ Feed cv fin out
/-- The rows of a call are met iff out is the compression of cv and m. That all other bits are the run's: round_iff, seqs_iff, symEq_iff. -/
theorem call_iff (cv m out) : CallRows cv m out ↔ out = compress cv m := by
  simp only [CallRows, srows_iff, rrow_iff, six_iff, feed_iff, compress_eq]
  constructor
  · rintro ⟨z, p, fin, h, rfl, rfl, rfl⟩
    rw [← iter_add, iter_congr cv h]
  · rintro rfl
    exact ⟨_, _, _, fun _ _ => rfl, rfl, rfl, by rw [← iter_add]⟩

/-! ### Chains with one P -/
section Chain
variable {V : Type} [AddCommGroup V] [Module F V] (dec : W × W × W × W → V) (mid : St) (blk : ℕ → V → ℕ → W)
def cut4 (s : St) : W × W × W × W := (s.a, s.b, s.c, s.d)
/-- The chain function: one compression from mid, cut to 16 bytes. -/
def step (i : ℕ) (x : V) : V := dec (cut4 (compress mid (blk i x)))
def Pair (fin : St) (y : W × W × W × W) : Prop :=
  τ fin.a mid.a (~~~y.1) ∧ τ fin.b mid.b (~~~y.2.1) ∧ τ fin.c mid.c (~~~y.2.2.1) ∧ τ fin.d mid.d (~~~y.2.2.2)
def ChainS (n : ℕ) (g : Lane) (σ e : V) : Prop :=
  ∃ (w : ℕ → V) (y : ℕ → W × W × W × W) (z : ℕ → ℕ → W) (p : St) (fin : ℕ → St), w 0 = σ ∧ w n = e ∧ RRow 4 mid (z 0) p ∧
    ∀ i < n, SRows (blk i (w i)) (z i) ∧ Six p (z i) (fin i) ∧ Pair mid (fin i) (y i) ∧ w (i + 1) = σ + g i • (dec (y i) + σ)
theorem pair_iff (fin y) : Pair mid fin y ↔ y = cut4 (feed mid fin) := by
  simp only [Pair, τ2_iff, cut4, feed, Prod.ext_iff, add_comm]
theorem chainS_iff (same : ∀ i x i' x', ∀ t < 4, blk i x t = blk i' x' t) (n : ℕ) (g : Lane) (σ e : V) :
    ChainS dec mid blk n g σ e ↔ ChainRows (step dec mid blk) n g σ e := by
  have four : ∀ i x i' x', iter mid (fun t => sched (blk i x) t + K t) 4 = iter mid (fun t => sched (blk i' x') t + K t) 4 :=
    fun i x i' x' => iter_congr _ fun t ht => by
      rw [sched, if_pos (by omega), sched, if_pos (by omega), same i x i' x' t ht]
  simp only [ChainS, ChainRows, srows_iff, rrow_iff, six_iff, pair_iff]
  constructor
  · rintro ⟨w, y, z, p, fin, h0, hn, rfl, h⟩
    refine ⟨w, h0, fun i hi => ?_, hn⟩
    obtain ⟨a, b, c, d⟩ := h i hi
    have p4 : iter mid (z 0) 4 = iter mid (z i) 4 := by
      rw [iter_congr mid fun t ht => (h 0 (by omega)).1 t (by omega), four 0 _ i (w i),
        iter_congr mid (z := z i) fun t ht => a t (by omega)]
    rw [p4, ← iter_add, iter_congr mid a] at b
    rw [d, step, compress_eq, ← b, ← c]
  · rintro ⟨w, h0, h, hn⟩
    refine ⟨w, fun i => cut4 (compress mid (blk i (w i))), fun i t => sched (blk i (w i)) t + K t, _, _, h0, hn, rfl,
      fun i hi => ⟨fun _ _ => rfl, rfl, ?_, h i hi⟩⟩
    beta_reduce
    rw [four 0 _ i (w i), ← iter_add (z := fun t => sched (blk i (w i)) t + K t), compress_eq]
end Chain

/-- Chained calls give the iterated hash. -/
def md (iv : St) (blk : ℕ → ℕ → W) : ℕ → St
  | 0 => iv
  | j+1 => compress (md iv blk j) (blk j)
theorem md_iff (iv : St) (blk : ℕ → ℕ → W) (n : ℕ) (out : St) :
    (∃ cv : ℕ → St, cv 0 = iv ∧ cv n = out ∧ ∀ j < n, CallRows (cv j) (blk j) (cv (j + 1))) ↔ out = md iv blk n := by
  simp only [call_iff]
  constructor
  · rintro ⟨cv, rfl, rfl, h⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [h n n.lt_succ_self, md, ← ih fun j hj => h j (by omega)]
  · rintro rfl
    exact ⟨md iv blk, rfl, rfl, fun _ _ => rfl⟩
end FlatLedger.Gate.ShaRows
