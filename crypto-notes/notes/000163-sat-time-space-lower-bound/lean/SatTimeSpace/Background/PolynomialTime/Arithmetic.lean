import SatTimeSpace.Background.PolynomialTime.Loops
import SatTimeSpace.Background.PolynomialTime.Schoolbook
/-!
# Arithmetic on binary numbers takes polynomial time
-/
namespace SatTimeSpace
open Schoolbook

variable {α β σ : Type} [Enc α] [Enc β] [Enc σ] {a b : α → ℕ}

/-! ## Single digits -/

namespace PolyTime

@[pt] protected theorem bits (ha : PolyTime a) : PolyTime fun x => (a x).bits :=
  ha.of_enc (fun _ => rfl) ha.poly

theorem of_bits {l : α → List Bool} (hl : PolyTime l) (digits : ∀ x, (a x).bits = l x) : PolyTime a :=
  have computed : PolyTime fun x => (a x).bits := hl.congr digits
  computed.of_enc (fun _ => rfl) computed.poly

theorem half (ha : PolyTime a) : PolyTime fun x => a x / 2 :=
  ha.bits.tail.of_bits fun x => (a x).div2_bits_eq_tail

@[pt] theorem bodd (ha : PolyTime a) : PolyTime fun x => (a x).bodd :=
  (ha.bits.headD (const (c := false))).congr fun x => by
    rw [Nat.bodd_eq_bits_head]; cases (a x).bits <;> rfl

theorem eq_zero (ha : PolyTime a) : PolyPred fun x => a x = 0 :=
  .of_bool ha.bits.isEmpty fun x => by simpa using (length_bits_le (n := a x) (k := 0)).symm

@[pt] theorem natBit {p : α → Bool} (ha : PolyTime a) (hp : PolyTime p) :
    PolyTime fun x => Nat.bit (p x) (a x) := by
  refine of_bits (l := fun x => cond ((a x).bits.isEmpty && !p x) [] (p x :: (a x).bits)) (by pt)
    fun x => ?_
  by_cases zero : a x = 0
  · cases p x <;> simp [zero]
  · rw [Nat.bits_append_bit _ _ (absurd · zero), bits_of_ne_zero zero]; rfl

/-- Any function of one bit is computed by a case distinction. -/
theorem of_bit (f : α → Bool → β) {p : α → Bool} (hp : PolyTime p)
    (both : ∀ b, PolyTime fun x => f x b) : PolyTime fun x => f x (p x) :=
  (hp.cond (both true) (both false)).congr fun x => by cases p x <;> rfl

theorem gate (g : Gate) {p q c : α → Bool} (hp : PolyTime p) (hq : PolyTime q) (hc : PolyTime c) :
    PolyTime fun x => g (p x) (q x) (c x) :=
  of_bit (fun x p => g p (q x) (c x)) hp fun p => of_bit (fun x q => g p q (c x)) hq fun q =>
    of_bit (fun _ c => g p q c) hc fun _ => const

/-! ## The two ways through the digits -/

/-- Horner's rule: `G` is computed along the digits of its argument, from the highest. -/
theorem horner (G : α → ℕ → σ) {f : α → Bool → σ → σ} {l : α → List Bool} {B : α → ℕ}
    (hf : PolyTime3 f) (hl : PolyTime l) (start : PolyTime fun x => G x 0) (hB : Poly B)
    (step : ∀ x n p, f x p (G x n) = G x (Nat.bit p n))
    (short : ∀ x n, n ≤ ofBits (l x) → sz (G x n) ≤ B x) : PolyTime fun x => G x (ofBits (l x)) := by
  have computes (x) (l : List Bool) : l.foldr (f x) (G x 0) = G x (ofBits l) := by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.foldr_cons, ih, step, ofBits_cons]
  have leading (l : List Bool) (k) : ofBits (l.drop k) ≤ ofBits l := by
    rw [ofBits, List.map_drop, ← Nat.ofDigits_div_pow_eq_ofDigits_drop k two_pos _
      (List.forall_mem_map.2 fun b _ => b.toNat_lt)]
    exact Nat.div_le_self _ _
  exact (foldr hf start hl hB fun x k => by rw [computes]; exact short x _ (leading _ k)).congr
    fun x => (computes x _).symm

@[pt] protected theorem ofBits {l : α → List Bool} (hl : PolyTime l) :
    PolyTime fun x => ofBits (l x) :=
  horner (fun _ n => n) (f := fun _ p n => Nat.bit p n) (by pt) hl const
    ((Poly.const (c := 2)).mul (hl.poly.of_le fun x => length_le_sz (l x))) (fun _ _ _ => rfl)
    fun _ _ le => sz_nat_le (le.trans_lt (ofBits_lt _))

protected theorem ripple {digit carry : Gate} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => ripple digit carry (a x) (b x) := by
  have w : PolyTime fun z : α × Worksheet × Bool => z.2.1 := by pt
  have gates (g : Gate) := gate g w.fst.bodd w.snd.fst.bodd w.snd.snd.fst
  have oneColumn : PolyTime3 fun (_ : α) w (_ : Bool) => column digit carry w :=
    w.fst.half.pair <| w.snd.fst.half.pair <| (gates carry).pair <|
      w.snd.snd.snd.append ((gates digit).cons const)
  have sz_half (n : ℕ) : sz (n / 2) ≤ sz n := by
    show sz n.div2.bits ≤ sz n.bits
    simpa [Nat.div2_bits_eq_tail] using sz_drop n.bits 1
  have columns := foldl_grow (s := fun x => (a x, b x, false, [])) oneColumn (by pt)
    (ha.bits.append hb.bits) (Poly.const (c := 3)) fun _ ⟨a, b, c, written⟩ _ => by
      have := sz_half a
      have := sz_half b
      have := sz_bool (carry a.bodd b.bodd c)
      have := sz_bool (digit a.bodd b.bodd c)
      simp only [column, sz_pair, sz_append, sz_cons, sz_nil]
      omega
  exact (columns.snd.snd.snd.append (columns.snd.snd.fst.cons const)).ofBits

end PolyTime

/-! ## The operations -/

@[pt] theorem PolyPred.le (ha : PolyTime a) (hb : PolyTime b) : PolyPred fun x => a x ≤ b x :=
  (hb.ripple ha).eq_zero.congr fun x => le_iff (b x) (a x)

@[pt] theorem PolyPred.lt (ha : PolyTime a) (hb : PolyTime b) : PolyPred fun x => a x < b x :=
  (le hb ha).not.congr fun _ => Nat.not_le.symm

@[pt] theorem PolyPred.nat_eq (ha : PolyTime a) (hb : PolyTime b) : PolyPred fun x => a x = b x :=
  ((le ha hb).and (le hb ha)).congr fun _ => by omega

namespace PolyTime

@[pt] theorem add (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x + b x :=
  (ha.ripple hb).congr fun x => add_eq (a x) (b x)

@[pt] theorem sub (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x - b x :=
  (PolyTime.ite (PolyPred.le hb ha) (ha.ripple hb) const).congr fun x => sub_eq (a x) (b x)

@[pt] protected theorem min (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => min (a x) (b x) :=
  (PolyTime.ite (PolyPred.le ha hb) ha hb).congr fun _ => Nat.min_def

@[pt] theorem bitwise_and (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x &&& b x :=
  (ha.ripple hb).congr fun x => bitwise_eq (· && ·) rfl (a x) (b x)

@[pt] theorem bitwise_or (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x ||| b x :=
  (ha.ripple hb).congr fun x => bitwise_eq (· || ·) rfl (a x) (b x)

@[pt] theorem bitwise_xor (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x ^^^ b x :=
  (ha.ripple hb).congr fun x => bitwise_eq (· ^^ ·) rfl (a x) (b x)

@[pt] theorem mul (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x * b x := by
  refine (horner (fun x n => n * b x) (f := fun x => mulStep (b x)) (by unfold mulStep; pt) ha.bits
    (const.congr fun x => Nat.zero_mul (b x)) ((Poly.const (c := 2)).mul (ha.poly.add hb.poly))
    (fun x => mulStep_eq (b x)) fun x n le => sz_nat_le ?_).congr fun x => by rw [ofBits_bits]
  rw [ofBits_bits] at le
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul'' (le.trans_lt (lt_two_pow_sz _)) (lt_two_pow_sz _)

theorem div_mod (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => (a x / b x, a x % b x) := by
  refine (horner (fun x n => (n / b x, n % b x)) (f := fun x => divStep (b x))
    (B := fun x => 4 * sz (a x) + 1) (by unfold divStep; pt) ha.bits
    (by simp only [Nat.zero_div, Nat.zero_mod]; pt) ((Poly.const.mul ha.poly).add Poly.const)
    (fun x => divStep_eq (b x)) fun x n le => ?_).congr fun x => by rw [ofBits_bits]
  rw [ofBits_bits] at le
  have := sz_nat_mono (le_trans (Nat.div_le_self n (b x)) le)
  have := sz_nat_mono (le_trans (Nat.mod_le n (b x)) le)
  rw [sz_pair]; omega

@[pt] theorem div (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x / b x :=
  (ha.div_mod hb).fst

@[pt] theorem mod (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => a x % b x :=
  (ha.div_mod hb).snd

end PolyTime
end SatTimeSpace
