import NoisyXor.Levels
import NoisyXor.Parities.SquaredError
import Shared.Cryptography.OneWay.Counting
import Shared.Cryptography.Spaces

/-! # Circuits that compare squared errors

A squared error is a real number, but it depends only on how often each of a constant number of patterns occurs among the
samples. These counts have `O(log n)` bits together, so a circuit can look up any function of them in a table. For this
reason we need not assume, as the paper does, that the predicate has rational values. -/

noncomputable section
namespace NoisyXor.Parities.Checking
open Complexity Cryptography Finset

variable {k u N τ : ℕ}

/-- Any function of a sum over `N` patterns of `c` bits. -/
theorem hasCirc_statistic {Z : Type} [Bits Z] [Faithful Z] [Fintype Z] {c : ℕ} (hN : N ≤ 2 ^ τ) (hZ : len Z ≤ c) (hc : c ≤ τ)
    (φ : Z → ℝ) (Q : ℝ → F2) : HasCirc (fun p : Fin N → Z => Q (∑ j, φ (p j))) (2 ^ ((τ + 1) * 2 ^ c + 7 * τ + 6)) := by
  classical
  have count (z : Z) := hasCirc_bin_card univ (f := fun j (p : Fin N → Z) => if p j = z then 1 else 0)
    (fun j _ => (hasCirc_eq_const z).comp_proj (IsProj.apply j)) (τ + 1)
  have counts := HasCirc.pi_const (δ := fun _ : Z => Str (τ + 1)) (f := fun p z => bin (τ + 1) _) count
  refine (((HasCirc.table fun y : Z → Str (τ + 1) => Q (∑ z, num (y z) * φ z)).comp counts).congr fun p => ?_).mono ?_
  · have written (S : Finset (Fin N)) : num (bin (τ + 1) #S) = #S :=
      num_bin ((card_le_univ S).trans_lt (by have := Nat.two_pow_pos τ; rw [Fintype.card_fin]; omega))
    simp only [written]
    simp only [← sum_boole, sum_mul]
    rw [sum_comm]
    simp
  · have few : Fintype.card Z ≤ 2 ^ c := card_le_two_pow_len.trans (two_pow_le hZ)
    have patterns := few.trans (two_pow_le hc)
    have digits : τ + 1 ≤ 2 ^ τ := Nat.lt_two_pow_self
    have rows : Fintype.card (Z → Str (τ + 1)) ≤ 2 ^ ((τ + 1) * 2 ^ c) :=
      card_le_two_pow_len.trans (two_pow_le (by rw [mul_comm]; simpa using Nat.mul_le_mul_right (τ + 1) few))
    have row : len (Z → Str (τ + 1)) ≤ 2 ^ (τ + τ) := by simpa using mul_le_two_pow patterns digits
    rw [len_F2, card_univ, Fintype.card_fin]
    have table := mul_le_two_pow rows (add_le_two_pow row (le_refl (2 ^ 1)))
    have counting := mul_le_two_pow patterns <| mul_le_two_pow hN <|
      add_le_two_pow (show len Z ≤ 2 ^ τ by omega) (mul_le_two_pow digits (add_le_two_pow digits (le_refl (2 ^ 1))))
    exact (add_le_two_pow table counting).trans (two_pow_le (by omega))

abbrev Samples (k u N : ℕ) : Type := Fin N → (Fin k → Fin (2 ^ u)) × F2

/-- The squared error of the key `x`. -/
def keyError (P : Predicate k) (x : Str (2 ^ u)) (seen : Samples k u N) : ℝ := squaredError (fun a => P (x ∘ a)) seen

/-- All the numbers are small compared with `2 ^ τ`. -/
structure Fits (k u N τ : ℕ) : Prop where
  arity : 2 * k + 1 ≤ τ
  key : u ≤ τ
  samples : N ≤ 2 ^ τ

/-- The logarithm of the size of all the circuits below. -/
def cost (k τ : ℕ) : ℕ := (τ + 1) * 2 ^ (2 * k + 1) + 14 * τ + 12

theorem hasCirc_beats (fits : Fits k u N τ) (P P' : Predicate k) (c : ℝ) :
    HasCirc (fun q : Str (2 ^ u) × Str (2 ^ u) × Samples k u N =>
      if keyError P q.1 q.2.2 + c ≤ keyError P' q.2.1 q.2.2 then (1 : F2) else 0) (2 ^ cost k τ) := by
  obtain ⟨arity, key, samples⟩ := fits
  let Input := Str (2 ^ u) × Str (2 ^ u) × Samples k u N
  have small : τ < 2 ^ τ := Nat.lt_two_pow_self
  have read {x : Input → Str (2 ^ u)} (hx : IsProj x) (j : Fin N) :
      HasCirc (fun q => x q ∘ (q.2.2 j).1) (2 ^ (τ + (τ + (τ + 1 + 1)))) := by
    refine (HasCirc.pi_const fun l => HasCirc.lookup (a := fun q : Input => (q.2.2 j).1 l) (hx.hasCirc (s := 0))
      (IsProj.hasCirc (s := 0) ((IsProj.apply l).comp ((IsProj.apply j).comp IsProj.id.snd.snd).fst))).mono ?_
    simp only [Fintype.card_fin, len_positions, len_F2, zero_add]
    exact mul_le_two_pow (by omega) (mul_le_two_pow (two_pow_le key) (add_le_two_pow (by omega) le_rfl))
  have patterns := HasCirc.pi_const
      (f := fun (q : Input) j => (q.1 ∘ (q.2.2 j).1, q.2.1 ∘ (q.2.2 j).1, (q.2.2 j).2)) fun j =>
    (read IsProj.id.fst j).prodMk ((read IsProj.id.snd.fst j).prodMk
      (IsProj.hasCirc (s := 0) ((IsProj.apply j).comp IsProj.id.snd.snd).snd))
  have compare := hasCirc_statistic (Z := Str k × Str k × F2) samples (by simp; omega) arity
    (fun z => loss (P' z.2.1) z.2.2 - loss (P z.1) z.2.2) fun sum => if c ≤ sum then 1 else 0
  refine ((compare.comp patterns).congr fun q => ?_).mono ?_
  · simp only [keyError, squaredError, sum_sub_distrib, le_sub_iff_add_le']
  · rw [Fintype.card_fin, add_zero]
    exact (add_le_two_pow le_rfl (mul_le_two_pow samples (add_le_two_pow le_rfl le_rfl))).trans
      (two_pow_le (by unfold cost; omega))

/-- `best` picks from a list a key of least squared error. -/
structure PicksBest (P : Predicate k) {ι : Type} (best : (ι → Str (2 ^ u)) × Samples k u N → Str (2 ^ u)) : Prop where
  listed (list seen) : ∃ i, best (list, seen) = list i
  least (list seen i) : keyError P (best (list, seen)) seen ≤ keyError P (list i) seen

theorem exists_picksBest (fits : Fits k u N τ) (P : Predicate k) (ι : Type) [Fintype ι] [Nonempty ι]
    (few : Fintype.card ι ≤ 2 ^ τ) :
    ∃ best : (ι → Str (2 ^ u)) × Samples k u N → Str (2 ^ u),
      HasCirc best (2 ^ (cost k τ + 3 * τ + 4)) ∧ PicksBest P best := by
  have wins (i : ι) := HasCirc.prod univ fun i' _ => (hasCirc_beats fits P P 0).comp_proj
    (f := fun q : (ι → Str (2 ^ u)) × Samples k u N => (q.1 i, q.1 i', q.2)) (by fun_prop)
  obtain ⟨best, small, passes⟩ :=
    exists_hasCirc_passing wins (A := fun i q => q.1 i) (s := 0) fun i => IsProj.hasCirc (by fun_prop)
  have picks (list seen) :
      ∃ i, (∀ i', keyError P (list i) seen ≤ keyError P (list i') seen) ∧ best (list, seen) = list i := by
    have passes := passes (list, seen)
    simp only [prod_boole, add_zero, mem_univ, forall_true_left, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at passes
    exact passes (Finite.exists_min fun i => keyError P (list i) seen)
  refine ⟨best, small.mono ?_, fun list seen => (picks list seen).imp fun _ => And.right, fun list seen i' => ?_⟩
  · have key : len (Str (2 ^ u)) ≤ 2 ^ τ := le_trans (by simp) (two_pow_le fits.key)
    rw [card_univ, add_zero]
    generalize cost k τ = c
    have test := mul_le_two_pow few (add_le_two_pow (le_refl (2 ^ c)) (show 1 ≤ 2 ^ 0 by omega))
    exact (mul_le_two_pow few (add_le_two_pow test (mul_le_two_pow (show 3 ≤ 2 ^ 2 by omega) key))).trans
      (two_pow_le (by omega))
  · obtain ⟨i, least, eq⟩ := picks list seen
    exact eq ▸ least i'

end NoisyXor.Parities.Checking
