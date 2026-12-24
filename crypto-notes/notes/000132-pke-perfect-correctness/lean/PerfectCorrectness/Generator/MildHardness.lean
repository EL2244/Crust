import PerfectCorrectness.Generator.Background
import PerfectCorrectness.Generator.Extension
import Shared.Algebra.Primes.Bertrand

/-!
# From hardness in the worst case to mild hardness on average

The *encoding* of `h` takes a point and a value, written in binary, and says whether the low-degree extension of `h` has
that value at that point. It has `O(ℓ + log t)` input bits. A circuit that computes the encoding on all but a fraction
`1 / poly(ℓ, t)` of its inputs gives a circuit that computes `h` everywhere, by interpolation along random lines.
-/

noncomputable section
namespace PerfectCorrectness.Generator
open Complexity Cryptography Finset

/-! ## The encoding -/

section
variable (ℓ t : ℕ)

/-- A grid of side `t + 1` and of this dimension has room for all `2 ^ ℓ` inputs. -/
def dimension : ℕ := ℓ / Nat.log 2 t + 1

/-- Interpolation uses this many points of a line. -/
abbrev samples : ℕ := dimension ℓ t * (t + 1) + 1

/-- The size of the field: the first prime above the number of samples. -/
def modulus : ℕ := Nat.find (Nat.exists_prime_lt_and_le_two_mul (samples ℓ t) (Nat.succ_ne_zero _))

theorem modulus_spec : (modulus ℓ t).Prime ∧ samples ℓ t < modulus ℓ t ∧ modulus ℓ t ≤ 2 * samples ℓ t :=
  Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (samples ℓ t) (Nat.succ_ne_zero _))

instance : Fact (modulus ℓ t).Prime := ⟨(modulus_spec ℓ t).1⟩

/-- The field, and the points at which the extension is evaluated. -/
abbrev Value : Type := ZMod (modulus ℓ t)
@[inherit_doc Value] abbrev Point : Type := Fin (dimension ℓ t) → Value ℓ t

/-- The number of bits of a point and a value. -/
def encodedLength : ℕ := Nat.log 2 (modulus ℓ t ^ (dimension ℓ t + 1)) + 1

/-- The decoder tolerates one error among this many inputs. -/
def tolerance : ℕ := 8 * samples ℓ t * modulus ℓ t

end

variable {ℓ t : ℕ}

/-- An input is placed in the grid by its digits in base `t + 1`. -/
def place (t : ℕ) (x : Str ℓ) (j : Fin (dimension ℓ t)) : ℕ := digit (t + 1) (num x) j

/-- A value and the coordinates of a point are the digits of one number, which is written in binary. -/
def writeClaim (z : Point ℓ t) (v : Value ℓ t) : Str (encodedLength ℓ t) :=
  bin _ (v.val + modulus ℓ t * ∑ j, (z j).val * modulus ℓ t ^ j.val)

/-- Digit number `j` of that number. -/
def readDigit (y : Str (encodedLength ℓ t)) (j : ℕ) : Value ℓ t := (digit (modulus ℓ t) (num y) j : ℕ)

/-- The mildly hard function. -/
def encoding (h : Str ℓ → F2) (t : ℕ) (y : Str (encodedLength ℓ t)) : F2 :=
  if extension (t + 1) (place t) h (fun j => readDigit y (j + 1)) = readDigit y 0 then 1 else 0

theorem place_injective (two : 2 ≤ t) : Function.Injective (place (ℓ := ℓ) t) := by
  have room : 2 ^ ℓ ≤ (t + 1) ^ dimension ℓ t := calc
    2 ^ ℓ ≤ 2 ^ (Nat.log 2 t * dimension ℓ t) :=
      Nat.pow_le_pow_right two_pos (Nat.lt_mul_div_succ ℓ (Nat.log_pos one_lt_two two)).le
    _ ≤ _ := (pow_mul ..).trans_le (Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 (by omega)).trans t.le_succ) _)
  exact fun x y eq => num_injective <|
    eq_of_digit_eq ((num_lt x).trans_le room) ((num_lt y).trans_le room) (congrFun eq)

theorem readDigit_writeClaim (z : Point ℓ t) (v : Value ℓ t) :
    readDigit (writeClaim z v) 0 = v ∧ ∀ j, readDigit (writeClaim z v) (j.val + 1) = z j := by
  let all : Fin (dimension ℓ t + 1) → Value ℓ t := Fin.cons v z
  have small (j) : (all j).val < modulus ℓ t := ZMod.val_lt _
  have read (j : Fin (dimension ℓ t + 1)) : readDigit (writeClaim z v) j = all j := by
    have number : writeClaim z v = bin _ (∑ j, (all j).val * modulus ℓ t ^ j.val) := by
      simp [writeClaim, all, Fin.sum_univ_succ (n := dimension ℓ t), mul_sum, pow_succ', mul_left_comm]
    have fits : _ < 2 ^ encodedLength ℓ t := (sum_digits_lt small).trans (Nat.lt_pow_succ_log_self one_lt_two _)
    rw [readDigit, number, num_bin fits, digit_sum small]
    simp
  exact ⟨by simpa [all] using read 0, fun j => by simpa [all] using read j.succ⟩

theorem encoding_writeClaim (h : Str ℓ → F2) (z : Point ℓ t) (v : Value ℓ t) :
    encoding h t (writeClaim z v) = 1 ↔ extension (t + 1) (place t) h z = v := by
  simp [encoding, readDigit_writeClaim]

/-- At least half of all strings are claims, so a rare event among strings concerns few points. -/
theorem pr_exists_claim_le (E : Str (encodedLength ℓ t) → Prop) :
    ((unif (Point ℓ t)).pr fun z => ∃ v, E (writeClaim z v)) ≤ 2 * modulus ℓ t * (unif _).pr E := by
  classical
  have pos := (modulus_spec ℓ t).1.pos
  have fewer : #{z : Point ℓ t | ∃ v, E (writeClaim z v)} ≤ #{y | E y} := by
    refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun y (j : Fin _) => readDigit y (j + 1)))
    obtain ⟨v, hv⟩ := (mem_filter.1 hz).2
    exact mem_image.2 ⟨_, mem_filter.2 ⟨mem_univ _, hv⟩, funext (readDigit_writeClaim z v).2⟩
  have dense : Fintype.card (Str (encodedLength ℓ t)) ≤ 2 * modulus ℓ t * Fintype.card (Point ℓ t) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [encodedLength, pow_succ', mul_assoc, ← pow_succ' (modulus ℓ t)]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.pow_pos pos).ne')
  rw [pr_unif, pr_unif, ← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)]
  exact_mod_cast (Nat.mul_le_mul fewer dense).trans_eq (by ring)

/-! ## The decoder -/

/-- Sample number `k` on the line that leaves the place of `x` in the direction `r`. -/
def onLine (r : Point ℓ t) (x : Str ℓ) (k : Fin (samples ℓ t)) : Point ℓ t :=
  fun j => (place t x j : Value ℓ t) + ((k.val + 1 : ℕ) : Value ℓ t) * r j

/-- The decoder asks about every value at every sample. -/
def questions (r : Point ℓ t) (x : Str ℓ) (k : Fin (samples ℓ t)) (v : Value ℓ t) : Str (encodedLength ℓ t) :=
  writeClaim (onLine r x k) v

/-- It then interpolates the values that were confirmed. -/
def verdict (weight : Fin (samples ℓ t) → Value ℓ t) (answer : Fin (samples ℓ t) → Value ℓ t → F2) : F2 :=
  if ∑ k, weight k * ∑ v, (if answer k v = 1 then v else 0) = 0 then 0 else 1

/-- The guess at `h x` that a circuit `C` for the encoding gives along the direction `r`. -/
def decode (C : Str (encodedLength ℓ t) → F2) (r : Point ℓ t) (x : Str ℓ) : F2 :=
  verdict (interpolationWeight _ _) fun k v => C (questions r x k v)

theorem decode_eq (two : 2 ≤ t) {h : Str ℓ → F2} {C : Str (encodedLength ℓ t) → F2} {r : Point ℓ t} {x : Str ℓ}
    (right : ∀ k v, C (questions r x k v) = encoding h t (questions r x k v)) : decode C r x = h x := by
  have values (k) : ∑ v, (if C (questions r x k v) = 1 then v else 0) = extension (t + 1) (place t) h (onLine r x k) := by
    simp only [right]
    simp [questions, encoding_writeClaim]
  have large : t + 1 ≤ modulus ℓ t :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans ((Nat.le_succ _).trans (modulus_spec ℓ t).2.1.le)
  have determined := extension_ne_zero_iff (place_injective two) (fun _ _ => Nat.mod_lt _ t.succ_pos) large h x
  rw [extension_interpolate h _ r] at determined
  simp only [decode, verdict, values]
  split_ifs with zero
  · exact ((F2.eq_zero_or_one (h x)).resolve_right fun one => determined.2 one zero).symm
  · exact (determined.1 zero).symm

/-- Each sample on a random line is a uniform point. -/
theorem law_onLine (x : Str ℓ) (k : Fin (samples ℓ t)) : (law fun r => onLine r x k) = unif (Point ℓ t) := by
  have ne : ((k.val + 1 : ℕ) : Value ℓ t) ≠ 0 := fun zero =>
    (Nat.le_of_dvd k.val.succ_pos ((ZMod.natCast_eq_zero_iff _ _).1 zero)).not_gt
      ((Nat.succ_le_of_lt k.2).trans_lt (modulus_spec ℓ t).2.1)
  exact law_bijective <| Finite.injective_iff_bijective.1 fun r r' eq =>
    funext fun j => mul_left_cancel₀ ne (add_left_cancel (congrFun eq j))

/-- So a circuit with few errors is likely to answer all the questions correctly, whatever `x` is. -/
theorem pr_decode_ne (two : 2 ≤ t) {h : Str ℓ → F2} {C : Str (encodedLength ℓ t) → F2}
    (close : ((unif _).pr fun y => C y ≠ encoding h t y) ≤ 1 / tolerance ℓ t) (x : Str ℓ) :
    ((unif (Point ℓ t)).pr fun r => decode C r x ≠ h x) ≤ 1 / 4 := calc
  _ ≤ (unif (Point ℓ t)).pr fun r => ∃ k v, C (questions r x k v) ≠ encoding h t (questions r x k v) :=
    Law.pr_mono _ fun r wrong => by
      by_contra! right
      exact wrong (decode_eq two right)
  _ ≤ Fintype.card (Fin (samples ℓ t)) * (2 * modulus ℓ t * (1 / tolerance ℓ t)) :=
    Law.pr_exists_le_card_mul_const _ fun k =>
      (pr_unif_comp (law_onLine x k) fun z => ∃ v, C (writeClaim z v) ≠ encoding h t (writeClaim z v)).trans_le <|
        (pr_exists_claim_le fun y => C y ≠ encoding h t y).trans (by gcongr)
  _ = 1 / 4 := by
    have : (modulus ℓ t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have : (samples ℓ t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [Fintype.card_fin, tolerance, Nat.cast_mul, Nat.cast_mul]
    field_simp
    norm_num

/-! ## Costs -/

section
variable {α : Type} {e : α → Tree} {ℓ t : α → ℕ} (hℓ : PTime e ℓ) (ht : PTime e t)
include hℓ ht

@[ptime] theorem ptime_dimension : PTime e fun a => dimension (ℓ a) (t a) := by
  unfold dimension
  ptime

@[ptime] theorem ptime_samples : PTime e fun a => samples (ℓ a) (t a) := by
  unfold samples
  ptime

@[ptime] theorem ptime_modulus : PTime e fun a => modulus (ℓ a) (t a) :=
  .find _ (by ptime) <| (show PTime e fun a => 2 * samples (ℓ a) (t a) by ptime).pbound.of_le fun _ => (modulus_spec _ _).2.2

@[ptime] theorem ptime_encodedLength : PTime e fun a => encodedLength (ℓ a) (t a) := by
  have : PTime e fun a => Nat.log 2 (modulus (ℓ a) (t a) ^ (dimension (ℓ a) (t a) + 1)) :=
    BTime.log (by polytime) (by polytime)
  unfold encodedLength
  ptime

@[ptime] theorem ptime_tolerance : PTime e fun a => tolerance (ℓ a) (t a) := by
  unfold tolerance
  ptime

@[ptime] theorem ptime_place {x : ∀ a, Str (ℓ a)} {j : ∀ a, Fin (dimension (ℓ a) (t a))} (hx : PTime e x) (hj : PTime e j) :
    PTime e fun a => place (t a) (x a) (j a) :=
  ptime_digit (by ptime) (fun _ => Nat.succ_pos _) (btime_num hℓ hx) (by ptime)

@[ptime] theorem ptime_readDigit {y : ∀ a, Str (encodedLength (ℓ a) (t a))} {j : α → ℕ} (hy : PTime e y) (hj : PTime e j) :
    PTime e fun a => readDigit (y a) (j a) :=
  .natCast (by ptime) (by ptime) (ptime_digit (by ptime) (fun _ => (modulus_spec _ _).1.pos) (btime_num (by ptime) hy) hj)

@[ptime] theorem ptime_writeClaim {z : ∀ a, Point (ℓ a) (t a)} {v : ∀ a, Value (ℓ a) (t a)} (hz : PTime e z)
    (hv : PTime e v) : PTime e fun a => writeClaim (z a) (v a) :=
  ptime_bin (by ptime) (by polytime)

/-- The encoding is computed in polynomial time from the truth table of `h`. -/
@[ptime] theorem ptime_encoding {h : ∀ a, Str (ℓ a) → F2} {y : ∀ a, Str (encodedLength (ℓ a) (t a))} (hh : PTime e h)
    (hy : PTime e y) : PTime e fun a => encoding (h a) (t a) (y a) := by
  have := hh.listed
  unfold encoding extension
  ptime

end

theorem hasCirc_decode : ∃ cost : ℕ × ℕ → ℕ, PBound enc cost ∧
    ∀ ℓ t (C : Str (encodedLength ℓ t) → F2) S, HasCirc C S → ∀ r,
      HasCirc (decode C r) (cost (ℓ, t) + samples ℓ t * modulus ℓ t * S) := by
  obtain ⟨s, hs, ask⟩ := hasCirc_of_advice (e := enc) (fun a : ℕ × ℕ => questions (ℓ := a.1) (t := a.2))
    (by unfold questions onLine; ptime)
  obtain ⟨s', hs', finish⟩ := hasCirc_of_advice (e := enc) (fun a : ℕ × ℕ => verdict (ℓ := a.1) (t := a.2))
    (by unfold verdict; ptime)
  refine ⟨_, hs.add hs', fun ℓ t C S hC r => ?_⟩
  have answer : HasCirc (fun (y : Fin (samples ℓ t) → Value ℓ t → Str _) k v => C (y k v)) _ :=
    .pi_const fun k => .pi_const fun v => hC.comp_proj (by fun_prop)
  refine ((finish (ℓ, t) _).comp (answer.comp (ask (ℓ, t) r))).mono (le_of_eq ?_)
  rw [Fintype.card_fin, ZMod.card]
  ring

/-- **The encoding is mildly hard.** A circuit of size `poly(ℓ, t)` that is close to it gives one for `h`. -/
theorem mildly_hard {S : ℕ × ℕ → ℕ} (hS : PBound enc S) : ∃ a, ∀ ℓ t (h : Str ℓ → F2), 2 ≤ t → ℓ ≤ t → ¬HasCirc h (t ^ a) →
    ∀ C, HasCirc C (S (ℓ, t)) → 1 / tolerance ℓ t ≤ (unif _).pr fun y => C y ≠ encoding h t y := by
  obtain ⟨cost, hcost, small⟩ := hasCirc_decode
  have votes : PBound enc fun a : ℕ × ℕ => 8 * (a.1 + 1) := PTime.pbound (by ptime)
  have asked : PBound enc fun a : ℕ × ℕ => samples a.1 a.2 * modulus a.1 a.2 := PTime.pbound (by ptime)
  obtain ⟨a, le⟩ := le_pow_of_pbound ((votes.mul (hcost.add (asked.mul hS))).add ((votes.add (.const 2)).pow 3))
  refine ⟨a, fun ℓ t h two short hard C hC => le_of_not_gt fun close => hard ?_⟩
  exact (hasCirc_of_random _ (small ℓ t C _ hC) (pr_decode_ne two close.le)).mono (le ℓ t two short)

end PerfectCorrectness.Generator
