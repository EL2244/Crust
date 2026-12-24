import ConstantNoise.Definitions.Strings
import Shared.Complexity.Circuit.Numbers

/-!
# Circuits for counting, adding and comparing

The machine can only add modulo 2, so the solvers do their arithmetic with the schoolbook circuits. A number is a string of
`b` bits, lowest first, and sums wrap around modulo 2^b.
-/

noncomputable section
namespace ConstantNoise.Binary
open Complexity Finset
variable {b : ℕ}

theorem num_eq_tail (x : Str (b + 1)) : num x = 2 * num (Fin.tail x) + (x 0).val := by
  simp only [num, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, mul_sum, Fin.tail]
  rw [add_comm]
  exact congrArg (· + _) (sum_congr rfl fun i _ => by ring)

theorem bin_eq_cons {n high : ℕ} {low : F2} (h : n = 2 * high + low.val) : bin (b + 1) n = Fin.cons low (bin b high) := by
  refine num_injective ?_
  have := ZMod.val_lt low
  rw [num_bin_eq_mod, num_eq_tail, Fin.tail_cons, Fin.cons_zero, num_bin_eq_mod, pow_succ', Nat.mod_mul,
    show n / 2 = high by omega]
  omega

theorem bin_num_bin_add (x y : ℕ) : bin b (num (bin b x) + y) = bin b (x + y) := by
  rw [num_bin_eq_mod, ← bin_mod, Nat.mod_add_mod, bin_mod]

/-- Adding a bit takes a half adder for each digit. -/
theorem hasCirc_increment (b : ℕ) : HasCirc (fun p : Str b × F2 => bin b (num p.1 + p.2.val)) (2 * b) := by
  induction b with
  | zero => exact (IsProj.pi fun i => i.elim0).hasCirc
  | succ b ih =>
    have gate (op : F2 → F2 → F2) : HasCirc (fun p : Str (b + 1) × F2 => op (p.1 0) p.2) 1 :=
      IsProj.op op (by fun_prop) (by fun_prop)
    have high : HasCirc (fun p : Str (b + 1) × F2 => Fin.tail p.1) 0 := IsProj.id.fst.tail.hasCirc
    refine (((IsProj.cons IsProj.id.fst IsProj.id.snd).comp_circ
      ((gate (· + ·)).prodMk (ih.comp (high.prodMk (gate (· * ·)))))).mono (by omega)).congr fun p => bin_eq_cons ?_
    have half : ∀ x c : F2, x.val + c.val = 2 * (x * c).val + (x + c).val := by decide
    have := half (p.1 0) p.2
    rw [num_eq_tail]
    dsimp only
    omega

/-- Adding two numbers takes a full adder for each digit. The last carry is dropped. -/
theorem hasCirc_add (b : ℕ) : HasCirc (fun p : Str b × Str b => bin b (num p.1 + num p.2)) (5 * b) :=
  ((IsProj.pi fun i : Fin b => IsProj.apply i.castSucc).comp_circ (hasCirc_num_add b) :)

theorem hasCirc_lt (b : ℕ) : HasCirc (fun p : Str b × Str b => if num p.1 < num p.2 then (1 : F2) else 0) (4 * b) :=
  hasCirc_decide.1 (hasCirc_num_lt b)

/-- Counting how many of some conditions hold. -/
theorem hasCirc_count {α ι : Type} [Bits α] {s : ℕ} (T : Finset ι) {E : α → ι → Prop} [∀ a i, Decidable (E a i)]
    (h : ∀ i, HasCirc (fun a => if E a i then (1 : F2) else 0) s) (b : ℕ) :
    HasCirc (fun a => bin b #{i ∈ T | E a i}) (#T * (s + 2 * b)) := by
  induction T using Finset.cons_induction with
  | empty => exact (IsProj.const (bin b 0)).hasCirc
  | cons i T new ih =>
    refine (((hasCirc_increment b).comp (ih.prodMk (h i))).mono (by rw [card_cons]; linarith)).congr fun a => ?_
    dsimp only
    rw [bin_num_bin_add, card_filter, card_filter, sum_cons, add_comm]
    split_ifs <;> rfl

theorem hasCirc_dot {α : Type} [Bits α] {u v : α → Str b} (hu : IsProj u) (hv : IsProj v) :
    HasCirc (fun a => u a ⬝ᵥ v a) (2 * b) :=
  (HasCirc.sum univ fun i _ => IsProj.op (· * ·) ((IsProj.apply i).comp hu) ((IsProj.apply i).comp hv)).mono
    (by simp [len_F2, mul_comm])

end ConstantNoise.Binary
