import VrfRefine.AsconRingHash.Statement
import VrfRefine.AsconRing.Proof.Bits
/-! # Strings, numbers and bits -/
noncomputable section
namespace VrfRefine.AsconRingHash
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math VrfRefine.AsconRing
open Common (Bytes)
open Refine.Mldsa (read)
open VrfRefine.Primitives (le_bit bytes_ext el)

/-- Bit b of a stream. -/
def sb (f : Stream) (b : ℕ) : Bool := (f (b / 8)).val.testBit (b % 8)
/-- The word x stands in the stream from bit o on. -/
def At {ty : UScalarTy} (f : Stream) (o : ℕ) (x : UScalar ty) : Prop := ∀ b < ty.numBits, x.val.testBit b = sb f (o + b)
/-- Words as bytes. -/
def ws (l : List U64) : Bytes := l.flatMap fun x => le 8 x.val

theorem le_ext {n a b : ℕ} (h : ∀ i < 8 * n, a.testBit i = b.testBit i) : le n a = le n b :=
  bytes_ext (by simp) fun j hj => by rw [Rust.le_length] at hj; rw [le_bit, le_bit, h j hj]
theorem le_bits {n a b : ℕ} (h : le n a = le n b) (i) (hi : i < 8 * n) : a.testBit i = b.testBit i := by
  have := le_bit n a i; rw [h, le_bit] at this; simpa [hi] using this.symm
theorem le_inj {n a b : ℕ} (ha : a < 2 ^ (8 * n)) (hb : b < 2 ^ (8 * n)) (h : le n a = le n b) : a = b := by
  have := congrArg Rust.number h
  rwa [number_le, number_le, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem le_add (a b k : ℕ) : le (a + b) k = le a k ++ le b (k >>> (8 * a)) := by
  simp only [le, List.range_add, List.map_append, List.map_map, Nat.shiftRight_eq_div_pow, pow_mul]
  congr 1; refine List.map_congr_left fun i _ => ?_
  simp [Nat.div_div_eq_div_mul, pow_add]
theorem le_number (x : Bytes) : le x.length (Rust.number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * Rust.number x) / 256 = Rust.number x by omega, ih]
    congr 1; ext; simp
theorem high_bit {n k b : ℕ} (h : n < 2 ^ k) (hb : k ≤ b) : n.testBit b = false :=
  Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) hb))
theorem read_bit (f : Stream) (i n b : ℕ) (h : b < 8 * n) :
    ((read f i n).getD (b / 8) 0).val.testBit (b % 8) = sb f (8 * i + b) := by
  rw [List.getD_eq_getElem _ _ (by simp [Refine.Mldsa.read]; omega)]
  simp only [Refine.Mldsa.read, List.getElem_ofFn, sb]
  rw [show (8 * i + b) / 8 = i + b / 8 by omega, show (8 * i + b) % 8 = b % 8 by omega]
theorem lead_bit (f : Stream) {n b : ℕ} (h : b < 8 * n) : (lead f n).testBit b = sb f b := by
  have e := le_number (read f 0 n)
  rw [show (read f 0 n).length = n by simp [Refine.Mldsa.read]] at e
  have := le_bit n (Rust.number (read f 0 n)) b
  rw [e, read_bit _ _ _ _ h, decide_eq_true h, Bool.true_and, Nat.zero_add] at this
  exact this.symm
theorem At.of_le {f : Stream} {n : ℕ} {x : U64} (h : le 8 x.val = read f (8 * n) 8) : At f (64 * n) x := fun b hb => by
  have hb : b < 8 * 8 := hb
  have := le_bit 8 x.val b
  rw [h, read_bit _ _ _ _ hb] at this
  simpa [hb, show 8 * (8 * n) = 64 * n by omega] using this.symm
theorem At.pair {f : Stream} {o : ℕ} {x y : U64} {z : U128} (hx : At f o x) (hy : At f (o + 64) y)
    (h : z.val = x.val ||| y.val <<< 64 % 2 ^ 128) : At f o z := fun b hb => by
  have hb : b < 128 := hb
  rw [h, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases c : b < 64
  · simp [hx b c, show ¬ b ≥ 64 by omega]
  · rw [high_bit (k := 64) (by scalar_tac) (by omega), hy (b - 64) (show _ < 64 by omega), show o + 64 + (b - 64) = o + b by omega]
    simp [hb, show b ≥ 64 by omega]
theorem At.word {ty f o n} {x : UScalar ty} (h : At f o x) (hn : o + ty.numBits ≤ 8 * n) : x.bv = word (lead f n) o ty.numBits :=
  BitVec.eq_of_getLsbD_eq fun b hb => by
    rw [Code.word, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, lead_bit _ (by omega), ← h b hb]; simp [hb]; rfl
theorem words_bit {f o} {l : List U64} (h : ∀ i < l.length, At f (o + 64 * i) l[i]!) {b} (hb : b < 64 * l.length) :
    (AsconRing.words l).testBit b = sb f (o + b) := by
  rw [testBit_words, h _ (by omega) _ (show _ < 64 by omega)]; congr 1; omega
theorem digest_of {f n} {a : Array U64 4#usize} (h : ∀ i < 4, At f (64 * i) a.val[i]!) (hn : 32 ≤ n) :
    digest a = word (lead f n) 0 256 := BitVec.eq_of_getLsbD_eq fun b hb => by
  simp only [digest, Code.word, BitVec.getLsbD_ofNat, Nat.shiftRight_zero]
  rw [words_bit (o := 0) (by simpa using h) (by simpa using hb), lead_bit _ (by omega), Nat.zero_add]
theorem state_of {f} {a : Array U64 5#usize} (h : ∀ i < 5, At f (64 * i) a.val[i]!) : state a = block (lead f 40) 0 := by
  funext i j; have := i.2; have := j.val_lt
  simp only [state, block, bit]
  rw [words_bit (o := 0) (by simpa using h) (by simp; omega), lead_bit _ (by omega), Nat.zero_add]

theorem u128_to_le (x : U128) : bytes (core.num.U128.to_le_bytes x).val = le 16 x.val := by
  simpa [core.num.U128.to_le_bytes] using toLE_bytes 16 x.bv
theorem ws_eq (l : List U64) : ws l = le (8 * l.length) (AsconRing.words l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, mul_add, add_comm, le_add, ws, List.flatMap_cons, ← ws, ih]
    congr 1 <;> refine le_ext fun i hi => ?_
    · rw [testBit_words, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; rfl
    · rw [Nat.testBit_shiftRight, testBit_words, testBit_words, show (8 * (8 * 1) + i) / 64 = i / 64 + 1 by omega,
        show (8 * (8 * 1) + i) % 64 = i % 64 by omega]; rfl
theorem enc_digest (a : Array U64 4#usize) : enc (digest a) = ws a.val := by
  rw [ws_eq, a.property]
  exact le_ext fun i hi => by simp [digest, Code.word, -Nat.reducePow, Nat.testBit_mod_two_pow, show i < 256 from hi]
theorem pack_bit {ι : Type} (n) (p : ι → ℕ) (x : ι → ZMod 2) {t} (ht : t < 8 * n) :
    (Nat.ofBits fun t : Fin (8 * n) => decide (∃ i, p i = t ∧ x i = 1)).testBit t = decide (∃ i, p i = t ∧ x i = 1) :=
  Nat.testBit_ofBits_lt _ _ ht
theorem bit_one {m i : ℕ} : bit m i = 1 ↔ m.testBit i = true := by unfold bit; split <;> simp [*]
theorem pack_eq {ι : Type} {n m a : ℕ} {p : ι → ℕ} {x : ι → ZMod 2} (hx : ∀ i, x i = bit m (a + p i))
    (h : ∀ t < 8 * n, m.testBit (a + t) = true → ∃ i, p i = t) : pack n p x = le n (m >>> a) := le_ext fun t ht => by
  rw [pack_bit n p x ht, Nat.testBit_shiftRight, Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨fun ⟨i, e, o⟩ => by rwa [hx, bit_one, e] at o, fun o => (h t ht o).imp fun i e => ⟨e, by rwa [hx, bit_one, e]⟩⟩
theorem one_ext {a b : ZMod 2} (h : a = 1 ↔ b = 1) : a = b := by revert a b; decide
theorem one_at {ι : Type} {p : ι → ℕ} (hp : Function.Injective p) (x : ι → ZMod 2) (i) : (∃ j, p j = p i ∧ x j = 1) ↔ x i = 1 :=
  ⟨fun ⟨_, e, o⟩ => hp e ▸ o, fun o => ⟨i, rfl, o⟩⟩
theorem pack_inj {ι : Type} {n} {p : ι → ℕ} (hp : Function.Injective p) (hn : ∀ i, p i < 8 * n) {x y : ι → ZMod 2}
    (h : pack n p x = pack n p y) : x = y := funext fun i => one_ext <| by
  have := le_bits h _ (hn i)
  rwa [pack_bit n p x (hn i), pack_bit n p y (hn i), decide_eq_decide, one_at hp, one_at hp] at this
theorem ofBlock_state (a : Array U64 5#usize) : ofBlock (state a) = ws a.val := by
  rw [ws_eq, a.property]
  refine pack_eq (a := 0) (fun p => by simp only [state, block, Nat.zero_add]; rfl) fun t ht _ => ⟨(⟨t / 64, by omega⟩, (t : ZMod 64)), ?_⟩
  simp only [ZMod.val_natCast]; omega
theorem ofFn_getElem {α : Type} [Inhabited α] {n} {l : List α} (h : l.length = n) : (List.ofFn fun i : Fin n => l[i.val]!) = l := by
  subst h; exact List.ext_getElem (by simp) fun i h1 h2 => by simp
theorem ofField_elements {n} {l : List U128} (h : l.length = n) :
    ofField (elements l : Fin n → _) = l.flatMap fun x => le 16 x.val := by
  conv_rhs => rw [← ofFn_getElem h]
  simp only [ofField, List.ofFn_eq_map, List.flatMap_map]; rfl
theorem take_step {α β : Type} [Inhabited α] (g : α → List β) {l : List α} {k} (h : k < l.length) :
    (l.take (k + 1)).flatMap g = (l.take k).flatMap g ++ g l[k]! := by
  rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem h, getElem!_pos l k h]; simp
end VrfRefine.AsconRingHash
