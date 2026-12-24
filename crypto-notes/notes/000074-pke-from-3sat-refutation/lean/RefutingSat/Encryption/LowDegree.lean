import RefutingSat.Encryption.Juntas
import Shared.Complexity.Bits.Coeff
import Shared.Probability.Triangular

/-!
# Polynomials of low degree (Step 2 of Proposition 9.3)

There are so few monomials of low degree that we can afford all of them. A uniform polynomial of low degree then hides
the low terms of anything that is added to it.
-/

noncomputable section
namespace RefutingSat
open Complexity Finset
open Classical

variable {V D A : Type} [Fintype V] [Fintype D] [Fintype A] {h : ℕ}

/-- The functions of degree at most `l`. -/
abbrev Low (V : Type) [Fintype V] (l : ℕ) : Type := degLE (V → F2) F2 l

/-- The monomials of degree above `l`. -/
abbrev High (D : Type) (l : ℕ) : Type := {I : Finset D // l < I.card}

/-- A monomial of degree at most `h`, as a list of its variables. -/
abbrev Monomial (V : Type) (h : ℕ) : Type := Fin h → Option V

/-- Without its high terms, a junta has low degree. -/
theorem degLE_add_high (l : ℕ) (φ : (D → F2) → F2) (v : D → V) :
    DegLE (fun S : V → F2 => φ (S ∘ v) + ∑ I : High D l, monomCoeff φ I * monom I.1 (S ∘ v)) l := by
  refine (DegLE.sum univ (f := fun (I : {I : Finset D // ¬l < I.card}) S => monomCoeff φ I * monom I.1 (S ∘ v))
    fun I _ => ((DegLE.const (d := 0) _).mul (.prod I.1 fun i _ => .apply (v i))).mono (by simpa using I.2)).congr
      fun S => ?_
  rw [eq_sum_monomCoeff φ, ← Fintype.sum_subtype_add_sum_subtype fun I : Finset D => l < I.card]
  exact add_add_cancel_middle ..

/-- A polynomial that is written around the point `s`, with the value `p.2` there. -/
def around (s : V → F2) : (Monomial V h × V → F2) × F2 →ₗ[F2] (V → F2) → F2 where
  toFun p S := ∑ m, p.1 m * (monVal m.1 S * (S m.2 + s m.2)) + p.2
  map_add' p q := funext fun S => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' c p := funext fun S => by rcases F2.eq_zero_or_one c with rfl | rfl <;> simp

theorem around_apply (s S : V → F2) (p : (Monomial V h × V → F2) × F2) :
    around s p S = ∑ m, p.1 m * (monVal m.1 S * (S m.2 + s m.2)) + p.2 := rfl

theorem degLE_around (s : V → F2) (p : (Monomial V h × V → F2) × F2) : DegLE (around s p) (h + 1) :=
  DegLE.add (.sum univ fun m _ => ((DegLE.const (d := 0) (p.1 m)).mul
    ((degLE_monVal m.1).mul ((DegLE.apply m.2).add (.const (s m.2))))).mono (by omega)) (.const p.2)

/-- Every polynomial of degree at most `h + 1` can be written around `s`. -/
theorem degLE_le_range_around (s : V → F2) : degLE (V → F2) F2 (h + 1) ≤ LinearMap.range (around (h := h) s) := by
  have monomial (I : Finset V) (low : I.card ≤ h + 1) : monom I ∈ LinearMap.range (around (h := h) s) := by
    induction I using Finset.induction with
    | empty => exact ⟨(0, 1), funext fun S => by simp [around_apply, monom]⟩
    | insert v I new ih =>
      rw [card_insert_of_notMem new] at low
      obtain ⟨J, same⟩ := exists_monVal_eq_monom I (Nat.le_of_succ_le_succ low)
      obtain ⟨p, eq⟩ := ih (by omega)
      refine ⟨(Pi.single (J, v) 1, 0) + s v • p, funext fun S => ?_⟩
      have expand : ∀ m x c : F2, m * (x + c) + c * m = x * m := by decide
      rw [map_add, map_smul, eq]
      simp [around_apply, Pi.single_apply, same, monom, prod_insert new, expand]
  intro f low
  obtain ⟨c, high, eq⟩ := DegLE.exists_coeff (f := f) low
  rw [show f = ∑ I, c I • monom I from funext fun x => by simp [eq]]
  refine Submodule.sum_mem _ fun I _ => ?_
  rcases le_or_gt I.card (h + 1) with low | large
  exacts [Submodule.smul_mem _ _ (monomial I low), by simp [high I large]]

/-- With uniform coefficients, these polynomials are uniform among those of degree at most `h + 1`. -/
theorem law_around (s : V → F2) :
    (law fun (p : A → (Monomial V h × V → F2) × F2) α => (⟨around s (p α), degLE_around s _⟩ : Low V (h + 1))) =
      unif _ :=
  law_pi_unif fun _ => law_of_surjective
    (AddMonoidHom.mk' (fun p => (⟨around s p, degLE_around s p⟩ : Low V (h + 1))) fun p q =>
      Subtype.ext (map_add _ p q))
    fun f => (degLE_le_range_around s f.2).imp fun _ => Subtype.ext

end RefutingSat
