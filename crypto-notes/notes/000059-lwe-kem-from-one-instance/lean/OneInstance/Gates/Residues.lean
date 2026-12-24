import OneInstance.Definitions.LWE
import OneInstance.Gates.Adder
import Shared.Cryptography.Spaces

/-!
# Arithmetic modulo 8191

The modulus is `2¹³ - 1`, so a carry out of the top digit comes back in at the bottom. An addition therefore takes two
binary adders, and doubling only rotates the wires. A product is a sum of 13 rotations.
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography

variable {α : Type} [Bits α] {s t : ℕ}

/-! ## The digits of a residue -/

private theorem thirteen_digits : Nat.clog 2 8191 = 13 := by decide +kernel

theorem len_Zq : len Zq = 13 := len_zmod.trans thirteen_digits

/-- The 13 binary digits of a residue. -/
def digits (x : Zq) : Fin 13 → F2 := bin 13 x.val

theorem num_digits (x : Zq) : num (digits x) = x.val := num_bin (x.val_lt.trans (by norm_num))

private theorem bit_eq_digit (i : Fin (Nat.clog 2 8191)) (x : Zq) :
    bit (α := Zq) i x = digits x (i.cast thirteen_digits) := by
  show ((x.val / 2 ^ i.val : ℕ) : F2) = binDigit x.val i.val
  rw [binDigit, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with h | h <;> simp [h]

theorem isProj_digits {f : α → Zq} (wires : IsProj f) : IsProj fun x => digits (f x) := by
  rintro ⟨i, _⟩
  have := wires (i.cast thirteen_digits.symm)
  rwa [funext fun x => bit_eq_digit (i.cast thirteen_digits.symm) (f x)] at this

/-- To compute a residue is to compute its digits. -/
theorem hasCirc_of_digits {f : α → Zq} {d : α → Fin 13 → F2} (circuit : HasCirc d s) (value : ∀ x, num (d x) = (f x).val) :
    HasCirc f s := by
  obtain ⟨n, few, wires, gates, output⟩ := circuit
  refine ⟨n, few, wires, gates, fun (i : Fin (Nat.clog 2 8191)) => ?_⟩
  have same (x : α) : bit (α := Zq) i (f x) = d x (i.cast thirteen_digits) := by rw [bit_eq_digit, digits, ← value, bin_num]
  rw [funext same]
  exact output ⟨i.cast thirteen_digits, ()⟩

/-! ## Sums and products -/

/-- One adder finds out whether `a + b + 1` overflows, and another adds this carry to `a + b`. -/
theorem hasCirc_add : HasCirc (fun p : Zq × Zq => p.1 + p.2) 130 := by
  obtain ⟨add, circuit, value⟩ := exists_adder 13
  have trial := circuit.comp_proj (f := fun p : Zq × Zq => (digits p.1, digits p.2, 1))
    ((isProj_digits IsProj.id.fst).prodMk ((isProj_digits IsProj.id.snd).prodMk (.const 1)))
  have final := circuit.comp_proj
    (f := fun p : (Zq × Zq) × (Fin (13 + 1) → F2) => (digits p.1.1, digits p.1.2, p.2 (.last 13)))
    ((isProj_digits IsProj.id.fst.fst).prodMk ((isProj_digits IsProj.id.fst.snd).prodMk (by fun_prop)))
  have dropCarry : IsProj fun d : Fin (13 + 1) → F2 => Fin.init d := by unfold Fin.init; fun_prop
  refine hasCirc_of_digits (dropCarry.comp_circ (trial.share final)) fun (a, b) => ?_
  dsimp only
  have first := value (digits a) (digits b) 1
  generalize add (digits a, digits b, 1) = u at first ⊢
  have second := value (digits a) (digits b) (u (.last 13))
  generalize add (digits a, digits b, u (.last 13)) = v at second ⊢
  rw [num_succ (b := 13), num_digits, num_digits] at first second
  have := num_lt (Fin.init u)
  have := num_lt (Fin.init v)
  have := a.val_lt
  have := b.val_lt
  have : (1 : F2).val = 1 := rfl
  have carry : ∀ c : F2, c.val = 0 ∨ c.val = 1 := by decide
  rw [ZMod.val_add]
  rcases carry (u (.last 13)) with _ | _ <;> rcases carry (v (.last 13)) with _ | _ <;> omega

/-- Doubling moves the top digit to the bottom. -/
theorem hasCirc_double : HasCirc (fun x : Zq => x + x) 0 := by
  have rotate : IsProj fun d : Fin (12 + 1) → F2 => (Fin.cons (d (.last 12)) (Fin.init d) : Fin (12 + 1) → F2) :=
    (IsProj.apply _).cons (.pi fun i : Fin 12 => IsProj.apply (δ := fun _ => F2) i.castSucc)
  have shift {k : ℕ} (c : F2) (d : Fin k → F2) : num (Fin.cons c d : Fin (k + 1) → F2) = c.val + num d * 2 := by
    simp [num, Fin.sum_univ_succ, pow_succ, Finset.sum_mul, mul_assoc]
  refine hasCirc_of_digits (rotate.comp (isProj_digits .id)).hasCirc fun x => ?_
  have value := num_digits x
  rw [num_succ (b := 12)] at value
  have := num_lt (b := 12) (Fin.init (digits x))
  have := x.val_lt
  rw [shift, ZMod.val_add]
  omega

/-- Terms are added to a running total, one after another. -/
theorem hasCirc_add_sum {ι : Type} (terms : Finset ι) {c : α → Zq} {f : ι → α → Zq} (start : IsProj c)
    (step : ∀ i, HasCirc (fun p : α × Zq => p.2 + f i p.1) s) :
    HasCirc (fun x => c x + ∑ i ∈ terms, f i x) (terms.card * s) := by
  induction terms using Finset.cons_induction with
  | empty => exact start.hasCirc.congr (by simp)
  | cons i terms new before =>
    rw [Finset.card_cons, add_one_mul]
    exact (before.share (step i)).congr fun x => by rw [Finset.sum_cons]; ring

/-- A multiplication and an addition take `13 (13 + 130) = 1859` gates together. -/
theorem hasCirc_add_mul {c a b : α → Zq} (hc : IsProj c) (ha : IsProj a) (hb : IsProj b) :
    HasCirc (fun x => c x + a x * b x) 1859 := by
  have rotated (i : ℕ) : HasCirc (fun x => a x * 2 ^ i) 0 := by
    induction i with
    | zero => exact ha.hasCirc.congr (by simp)
    | succ i ih => exact (hasCirc_double.comp ih).congr fun x => by ring
  have term (i : Fin 13) : HasCirc (fun x => ((digits (b x) i).val : Zq) * (a x * 2 ^ i.val)) 13 := by
    have digit : HasCirc (fun x => digits (b x) i) 0 := ((IsProj.apply i).comp (isProj_digits hb)).hasCirc
    refine hasCirc_of_digits ((digit.smul ((isProj_digits .id).comp_circ (rotated i))).mono (by simp)) fun x => ?_
    rcases F2.eq_zero_or_one (digits (b x) i) with h | h
    · simp [h, num]
    · rw [h, one_smul, num_digits, show (1 : F2).val = 1 from rfl, Nat.cast_one, one_mul]
  have total := hasCirc_add_sum Finset.univ (f := fun (i : Fin 13) x => ((digits (b x) i).val : Zq) * (a x * 2 ^ i.val)) hc
    fun i => hasCirc_add.comp₂ (φ := (· + ·)) (IsProj.id.snd.hasCirc (s := 0)) ((term i).comp_proj IsProj.id.fst)
  refine (total.congr fun x => congrArg _ ?_).mono (by simp)
  conv_lhs => rw [← ZMod.natCast_zmod_val (b x), ← num_digits, num, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- Negation is a multiplication by `-1`. -/
theorem hasCirc_neg {a : α → Zq} (wires : IsProj a) : HasCirc (fun x => -a x) 1859 :=
  (hasCirc_add_mul (.const 0) (.const (-1)) wires).congr fun x => by ring

end OneInstance
