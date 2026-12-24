import PolynomialFactoring.Arithmetic.Search
import Shared.Algebra.Fields.Basic

/-!
# The set of roots of a polynomial

The roots that `g` has in the field with `q` elements are the roots of its greatest common divisor with `x ^ q - x`,
which is a product of distinct linear factors.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Polynomial

section Field

open Classical

variable {K : Type} [Field K] {g : K[X]} {S : Finset K}

/-- The roots of `g` in the field, without repetition. The zero polynomial is given none. -/
def zeros (g : K[X]) : Finset K := g.roots.toFinset

@[simp] theorem mem_zeros {x : K} : x ∈ zeros g ↔ g ≠ 0 ∧ g.eval x = 0 := by simp [zeros]

theorem card_zeros_le (g : K[X]) : (zeros g).card ≤ g.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' g)

theorem vanishing_zeros_dvd (g : K[X]) : vanishing (zeros g) ∣ g := vanishing_dvd_iff.2 fun _ hx => (mem_zeros.1 hx).2

variable [Fintype K]

/-- A divisor of a product of distinct linear factors is such a product. -/
theorem dvd_vanishing_zeros (dvd : g ∣ vanishing S) : g ∣ vanishing (zeros g) := by
  have ne := ne_zero_of_dvd_ne_zero (monic_vanishing S).ne_zero dvd
  have coprime : IsCoprime (vanishing (zeros g)ᶜ) g := isCoprime_vanishing_iff.2 (by simp [ne])
  refine coprime.symm.dvd_of_dvd_mul_right (dvd.trans (vanishing_dvd_iff.2 fun x _ => ?_))
  rw [eval_mul, mul_eq_zero, eval_vanishing_eq_zero, eval_vanishing_eq_zero, Finset.mem_compl]
  exact Classical.em _

/-- The set of roots of `g` is given by its greatest common divisor with `x ^ q - x`, where the power is taken
modulo `g`. -/
theorem vanishing_zeros_eq_gcd (ne : g ≠ 0) :
    vanishing (zeros g) = monicPart (EuclideanDomain.gcd g (X ^ Nat.card K %ₘ monicPart g - X)) := by
  have congruent {d : K[X]} (dvd : d ∣ g) : d ∣ X ^ Nat.card K %ₘ monicPart g - X ↔ d ∣ vanishing Finset.univ := by
    rw [vanishing_eq_prod, FiniteField.prod_X_sub_C, Nat.card_eq_fintype_card]
    refine dvd_iff_dvd_of_dvd_sub ?_
    rw [sub_sub_sub_cancel_right]
    exact (dvd.trans (associated_monicPart ne).dvd).trans (dvd_modByMonic_sub ..)
  obtain ⟨left, right⟩ := EuclideanDomain.gcd_dvd g (X ^ Nat.card K %ₘ monicPart g - X)
  refine eq_of_monic_of_associated (monic_vanishing _) (monic_monicPart _)
    (.trans (associated_of_dvd_dvd ?_ ?_) (associated_monicPart (ne_zero_of_dvd_ne_zero ne left)))
  · exact EuclideanDomain.dvd_gcd (vanishing_zeros_dvd g)
      ((congruent (vanishing_zeros_dvd g)).2 (vanishing_dvd_iff.2 fun x _ => by simp))
  · refine (dvd_vanishing_zeros ((congruent left).1 right)).trans (vanishing_dvd_iff.2 fun x hx => ?_)
    exact eval_vanishing_eq_zero.2 (mem_zeros.2 ⟨ne, eval_eq_zero_of_dvd_of_eval_eq_zero left (mem_zeros.1 hx).2⟩)

end Field

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)]

@[effective] theorem PTime.vanishingZeros [∀ a, Fintype (K a)] {g : ∀ a, (K a)[X]} (hK : Effective e K)
    (hg : PTime e g) : PTime e fun a => vanishing (zeros (g a)) := by
  classical
  have := PTime.powMod hK (PTime.X hK) hK.card (Modulus.monicPart hK hg)
  refine .congr (f := fun a => if g a = 0 then 1 else
    monicPart (EuclideanDomain.gcd (g a) (X ^ Nat.card (K a) %ₘ monicPart (g a) - X))) (by effective) fun a => ?_
  split_ifs with zero
  · simp [zero, zeros, vanishing]
  · convert vanishing_zeros_eq_gcd zero

end PolynomialFactoring
