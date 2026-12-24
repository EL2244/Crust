import OneUnknown.Definitions.Reductions
import Shared.Cryptography.Spaces
import Shared.Complexity.Circuit.Numbers

/-!
# Each operation has a small Boolean circuit

The circuits are the schoolbook ones. For residues of `b` binary digits, addition takes a number of gates linear in
`b`. Multiplication, conversion and rounding add one term for each digit. Inversion raises to a fixed power.
-/

noncomputable section
namespace OneUnknown
open Complexity Cryptography

variable {α : Type} [Bits α] {b r r' : ℕ}

/-! ## Binary numbers -/

theorem bits_residue [NeZero r] (x : ZMod r) : bits x = bin (Nat.clog 2 r) x.val := funext fun i => by
  change ((x.val / 2 ^ (i : Fin _).val : ℕ) : F2) = _
  rw [← ZMod.natCast_mod, bin, binDigit, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ (i : Fin _).val) with h | h <;> simp [h]

/-- The number `f x` has `b` binary digits, each of which is a bit of `x` or a constant. -/
structure Wired (b : ℕ) (f : α → ℕ) : Prop where
  digits : IsProj fun x => bin b (f x)
  fits : ∀ x, f x < 2 ^ b

theorem Wired.const {c : ℕ} (fits : c < 2 ^ b) : Wired b fun _ : α => c := ⟨.const _, fun _ => fits⟩

theorem Wired.num {f : α → Fin b → F2} (h : IsProj f) : Wired b fun x => num (f x) :=
  ⟨by simpa only [bin_num] using h, fun _ => num_lt _⟩

theorem Wired.val [NeZero r] {f : α → ZMod r} (h : IsProj f) (fits : r < 2 ^ b) : Wired b fun x => (f x).val := by
  refine ⟨.pi fun i => ?_, fun x => (f x).val_lt.trans fits⟩
  by_cases low : i < Nat.clog 2 r
  · have := (IsProj.apply (⟨i, low⟩ : Fin _)).comp h.bits
    simp only [bits_residue] at this
    exact this
  · have zero (x) : bin b (f x).val i = 0 := by
      simp [bin, binDigit, Nat.testBit_lt_two_pow ((f x).val_lt.trans_le
        ((Nat.le_pow_clog one_lt_two r).trans (Nat.pow_le_pow_right two_pos (not_lt.1 low))))]
    simpa only [zero] using IsProj.const (0 : F2)

theorem Wired.digit {f : α → ℕ} (h : Wired b f) {i : ℕ} (low : i < b) : IsProj fun x => binDigit (f x) i :=
  (IsProj.apply (δ := fun _ => F2) (⟨i, low⟩ : Fin b)).comp h.digits

theorem Wired.add {u v : α → ℕ} (hu : Wired b u) (hv : Wired b v) :
    HasCirc (fun x => bin (b + 1) (u x + v x)) (5 * b) :=
  ((hasCirc_num_add b).comp_proj (hu.digits.prodMk hv.digits)).congr fun x => by
    simp only [num_bin (hu.fits x), num_bin (hv.fits x)]

theorem Wired.lt {u v : α → ℕ} (hu : Wired b u) (hv : Wired b v) : HasCirc (fun x => decide (u x < v x)) (4 * b) :=
  ((hasCirc_num_lt b).comp_proj (hu.digits.prodMk hv.digits)).congr fun x => by
    simp only [num_bin (hu.fits x), num_bin (hv.fits x)]

/-- The high digits can be dropped. -/
theorem hasCirc_low_digits {f : α → ℕ} {c s : ℕ} (short : b ≤ c) (h : HasCirc (fun x => bin c (f x)) s) :
    HasCirc (fun x => bin b (f x)) s :=
  (IsProj.pi fun i => IsProj.apply (δ := fun _ => F2) (Fin.castLE short i)).comp_circ h

/-- A circuit for the digits of a residue is a circuit for the residue. -/
theorem hasCirc_of_digits [NeZero r] {f : α → ZMod r} {s : ℕ} (fits : r < 2 ^ b)
    (h : HasCirc (fun x => bin b (f x).val) s) :
    HasCirc f s :=
  hasCirc_bits.1 ((hasCirc_low_digits (Nat.clog_le_of_le_pow fits.le) h).congr fun _ => bits_residue _)

theorem len_le [NeZero r] (fits : r < 2 ^ b) : len (ZMod r) ≤ b := len_zmod.trans_le (Nat.clog_le_of_le_pow fits.le)

theorem mod_two_pow_succ (n i : ℕ) : n % 2 ^ (i + 1) = n % 2 ^ i + if binDigit n i = 1 then 2 ^ i else 0 := by
  rw [Nat.mod_pow_succ, binDigit, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

/-! ## Residues -/

variable [NeZero r] [NeZero r']

theorem sum_fits (fits : r < 2 ^ b) (x y : ZMod r) : x.val + y.val < 2 ^ (b + 1) := by
  have := x.val_lt
  have := y.val_lt
  omega

/-- Whether the sum of two residues needs no reduction. -/
theorem carry_circuit (fits : r < 2 ^ b) :
    HasCirc (fun x : ZMod r × ZMod r => decide (x.1.val + x.2.val < r)) (9 * b + 4) :=
  ((((Wired.num .id).lt (.const (c := r) (by omega))).comp
    ((Wired.val IsProj.id.fst fits).add (.val IsProj.id.snd fits))).congr fun x => by
      simp only [num_bin (sum_fits fits x.1 x.2)]).mono (by omega)

theorem add_circuit (fits : r < 2 ^ b) : HasCirc (fun x : ZMod r × ZMod r => x.1 + x.2) (17 * b + 9) := by
  have sum := Wired.num (b := b + 1) IsProj.id
  have reduce := HasCirc.ifThenElse (sum.lt (.const (c := r) (by omega)))
    (hasCirc_low_digits b.le_succ (sum.digits.hasCirc (s := 0)))
    (hasCirc_low_digits (c := b + 1 + 1) (by omega)
      (sum.add (.const (c := 2 ^ (b + 1) - r) (by have := NeZero.pos r; omega))))
  refine hasCirc_of_digits fits (((reduce.comp
    ((Wired.val IsProj.id.fst fits).add (.val IsProj.id.snd fits))).congr fun x => ?_).mono (by simp; omega))
  simp only [num_bin (sum_fits fits x.1 x.2)]
  split_ifs with small
  · rw [ZMod.val_add_of_lt small]
  · rw [ZMod.val_add_of_le (not_lt.1 small), ← bin_mod b (_ + (_ - _)),
      show x.1.val + x.2.val + (2 ^ (b + 1) - r) = x.1.val + x.2.val - r + 2 ^ b * 2 by omega,
      Nat.add_mul_mod_self_left, bin_mod]

/-- For each digit of the second factor, add the first factor if the digit is 1, and double it. -/
theorem mul_circuit (fits : r < 2 ^ b) : HasCirc (fun x : ZMod r × ZMod r => x.1 * x.2) (b * (37 * b + 18)) := by
  have all := IsProj.id (α := (ZMod r × ZMod r) × ZMod r × ZMod r)
  have loop := HasCirc.iterate (n := b) (t := 0) (s := 37 * b + 18)
    (st := fun i (x : ZMod r × ZMod r) => (x.1 * (x.2.val % 2 ^ i : ℕ), x.1 * 2 ^ i))
    (step := fun i y => (y.2.1 + if binDigit y.1.2.val i = 1 then y.2.2 else 0, y.2.2 + y.2.2))
    (((IsProj.const 0).prodMk IsProj.id.fst).hasCirc.congr fun x => by simp [Nat.mod_one])
    (fun i low => ((HasCirc.comp₂ (s := 0) (add_circuit fits) all.snd.fst.hasCirc
      (HasCirc.ite (u := 0) (s := 0) (t := 0) ((Wired.val all.fst.snd fits).digit low).hasCirc all.snd.snd.hasCirc
        (IsProj.const 0).hasCirc)).prodMk ((add_circuit fits).comp_proj (all.snd.snd.prodMk all.snd.snd))).mono
      (by have := len_le fits; omega))
    fun i _ x => by
      rw [mod_two_pow_succ]
      split_ifs <;> simp [pow_succ, mul_add, ← mul_assoc, mul_two]
  exact ((IsProj.id.fst.comp_circ loop).congr fun x => by
    simp [Nat.mod_eq_of_lt (x.2.val_lt.trans fits)]).mono (by omega)

/-- Long division of `a x + w` by `r`, for constants `a` and `w`. For each digit of `x` that is 1, add a constant to the
remainder, and another constant and the carry to the quotient. -/
theorem scale_circuit (fits : r < 2 ^ b) (fits' : r' < 2 ^ b) (a w : ℕ) (d : ZMod r') :
    HasCirc (fun x : ZMod r => (((a * x.val + w) / r : ℕ) : ZMod r') + d) (b * (52 * b + 22)) := by
  have all := IsProj.id (α := ZMod r × ZMod r' × ZMod r)
  have loop := HasCirc.iterate (n := b) (t := 0) (s := 52 * b + 22)
    (st := fun i (x : ZMod r) =>
      ((((a * (x.val % 2 ^ i) + w) / r : ℕ) : ZMod r') + d, ((a * (x.val % 2 ^ i) + w : ℕ) : ZMod r)))
    (step := fun i y => if binDigit y.1.val i = 1 then
      (y.2.1 + if y.2.2.val + ((a * 2 ^ i : ℕ) : ZMod r).val < r then ((a * 2 ^ i / r : ℕ) : ZMod r')
        else (a * 2 ^ i / r + 1 : ℕ), y.2.2 + (a * 2 ^ i : ℕ)) else y.2)
    ((IsProj.const _).hasCirc.congr fun x => by rw [pow_zero, Nat.mod_one])
    (fun i low => (HasCirc.ite (u := 0) (t := 0) ((Wired.val all.fst fits).digit low).hasCirc
      ((HasCirc.comp₂ (s := 0) (add_circuit fits') all.snd.fst.hasCirc
        (HasCirc.ifThenElse (s := 0) (t := 0) ((carry_circuit fits).comp_proj (all.snd.snd.prodMk (.const _)))
          (IsProj.const _).hasCirc (IsProj.const _).hasCirc)).prodMk
        ((add_circuit fits).comp_proj (all.snd.snd.prodMk (.const _)))) all.snd.hasCirc).mono
      (by have := len_le fits; have := len_le fits'; rw [len_prod]; omega))
    fun i _ x => by
      rw [mod_two_pow_succ]
      by_cases digit : binDigit x.val i = 1
      · simp only [digit, ite_true, ZMod.val_natCast, mul_add, add_right_comm _ (a * 2 ^ i) w,
          Nat.add_div (NeZero.pos r), ← not_le, ite_not]
        split_ifs <;> (push_cast; congr 1; ring)
      · simp only [digit, ite_false, add_zero]
  exact ((IsProj.id.fst.comp_circ loop).congr fun x => by
    simp only [Nat.mod_eq_of_lt (x.val_lt.trans fits)]).mono (by omega)

/-- Square and multiply. -/
theorem pow_circuit {s : ℕ} (mul : HasCirc (fun x : ZMod r × ZMod r => x.1 * x.2) s) {e : ℕ} (short : e < 2 ^ b) :
    HasCirc (fun x : ZMod r => x ^ e) (b * (2 * s)) := by
  induction b generalizing e with
  | zero => exact (IsProj.const 1).hasCirc.congr fun x => by rw [show e = 0 by omega, pow_zero]
  | succ b ih =>
    have all := IsProj.id (α := ZMod r × ZMod r)
    refine (((ih (e := e / 2) (by omega)).share (HasCirc.comp₂ (t := 0) mul (mul.comp_proj (all.snd.prodMk all.snd))
      (IsProj.ite (e % 2 = 1) all.fst (.const 1)).hasCirc)).congr fun x => ?_).mono (le_of_eq (by ring))
    conv_lhs => rw [← Nat.div_add_mod' e 2, pow_add, mul_two, pow_add]
    rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]

/-- By Euler's theorem, the inverse of a unit is its power with the exponent `φ(r) - 1`. -/
theorem inverse_circuit (fits : r < 2 ^ b) :
    HasCirc (fun x : ZMod r => Ring.inverse x) ((2 * b + 1) * (b * (37 * b + 18)) + 5 * b) := by
  have all := IsProj.id (α := ZMod r × ZMod r)
  refine (((pow_circuit (b := b) (mul_circuit fits) (e := r.totient - 1) (by have := r.totient_le; omega)).share
    (HasCirc.ifThenElse (s := 0) (t := 0) (HasCirc.decideEq (t := 0) (mul_circuit fits) (IsProj.const 1).hasCirc)
      all.snd.hasCirc (IsProj.const 0).hasCirc)).congr fun x => ?_).mono (by have := len_le fits; nlinarith)
  split_ifs with inverse
  · rw [← mul_one (Ring.inverse x), ← inverse, ← mul_assoc, Ring.inverse_mul_cancel _ (.of_mul_eq_one _ inverse),
      one_mul]
  · refine Ring.inverse_non_unit _ ?_
    rintro ⟨u, rfl⟩
    refine inverse ?_
    rw [← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.2 (NeZero.pos r)), ← Units.val_pow_eq_pow_val,
      ZMod.pow_totient, Units.val_one]

theorem operation_circuit {q : ℕ} {α β : Type} [Data α] [Data β] {f : α → β} (operation : Operation q f) :
    @HasCirc α β Data.bits Data.bits f (gatesPerStep q) := by
  set b := Nat.clog 2 q + 1
  have positive : 1 ≤ b := Nat.le_add_left _ _
  have total : (2 * b + 1) * (b * (37 * b + 18)) + 5 * b ≤ 100 * (b + 1) ^ 3 := by
    nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]
  refine @HasCirc.mono α β Data.bits Data.bits _ _ _ ?_ total
  have fits {c : ℕ} (le : c ≤ q) : c < 2 ^ b :=
    (le.trans (Nat.le_pow_clog one_lt_two q)).trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  induction operation with
  | logic gate =>
    exact (HasCirc.boolOp (s := 0) (t := 0) gate IsProj.id.fst.hasCirc IsProj.id.snd.hasCirc).mono (by omega)
  | add le => exact (add_circuit (fits le)).mono (by nlinarith)
  | sub le =>
    exact ((HasCirc.comp₂ (s := 0) (add_circuit (fits le)) IsProj.id.fst.hasCirc
      ((mul_circuit (fits le)).comp_proj ((IsProj.const (-1)).prodMk IsProj.id.snd))).congr
        (by simp [sub_eq_add_neg])).mono (by nlinarith)
  | mul le => exact (mul_circuit (fits le)).mono (by nlinarith)
  | inv le => exact inverse_circuit (fits le)
  | @equal r _ le =>
    exact (HasCirc.decideEq (β := ZMod r) (s := 0) (t := 0) IsProj.id.fst.hasCirc IsProj.id.snd.hasCirc).mono
      (by have := len_le (fits le); omega)
  | @select r _ le =>
    have x := IsProj.id (α := Bool × ZMod r × ZMod r)
    exact (HasCirc.ifThenElse (u := 0) (s := 0) (t := 0) (x.fst.hasCirc.congr (by simp))
      x.snd.fst.hasCirc x.snd.snd.hasCirc).mono (by have := len_le (fits le); omega)
  | @convert r r' _ _ le le' =>
    exact ((scale_circuit (fits le) (fits le') r 0 0).congr
      (by simp [Nat.mul_div_cancel_left _ (NeZero.pos r)])).mono (by nlinarith)
  | @round r r' _ _ o le le' =>
    refine ((scale_circuit (fits le) (fits le') r' (o : ZMod r).val (o / r : ℤ)).congr fun x => ?_).mono (by nlinarith)
    rw [← Int.cast_natCast, ← Int.cast_add, Int.natCast_div, Nat.cast_add, ZMod.val_intCast,
      ← Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 (NeZero.ne r)), add_assoc, Int.emod_add_mul_ediv, Nat.cast_mul,
      roundTo]

end OneUnknown
