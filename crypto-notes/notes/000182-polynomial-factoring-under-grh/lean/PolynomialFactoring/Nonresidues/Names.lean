import PolynomialFactoring.Algorithm.Counting
import PolynomialFactoring.Nonresidues.Cyclotomic

/-!
# The factors of a cyclotomic polynomial form an implicit set

Their keys are their values at a number `t` that tells them apart. Power sums give the polynomial of the keys, and then
the permutations of the factors as polynomials in the key.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Lagrange

theorem CountsTo.neZero {K : Type} [Field K] {r : ℕ} [NeZero r] (counts : CountsTo K r) : NeZero (r : K) :=
  ⟨counts r (NeZero.pos r) le_rfl⟩

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {r j : α → ℕ}
  [∀ a, Fact (r a).Prime] {t : ∀ a, K a} (hK : Effective e K) (hr : PTime e r)
include hK hr

theorem ptime_card_zmod : PTime e fun a => (Nat.card (K a) : ZMod (r a)) :=
  .of_val <| ((hK.card.modNat hr.btime).ptime (hr.pbound.of_le fun a => (Nat.mod_lt _ (NeZero.pos (r a))).le)).congr
    fun _ => ZMod.val_natCast ..

variable (counts : ∀ a, CountsTo (K a) (r a))
include counts

/-- The degree of the factors. -/
theorem ptime_orderOf_card : PTime e fun a => orderOf (Nat.card (K a) : ZMod (r a)) := by
  have test (q : ∀ a, ZMod (r a)) (hq : PTime e q) :
      PDec (ext e fun _ => ℕ) fun p => ∃ k ≤ p.2, 0 < k ∧ q p.1 ^ k = 1 := by polytime
  refine .of_pdec_le ((test _ (ptime_card_zmod hK hr)).congr fun p => ?_)
    (hr.pbound.of_le fun a => orderOf_le_card_univ.trans (ZMod.card _).le)
  have := hK.finite p.1
  have := (counts p.1).neZero
  exact ⟨fun le => ⟨_, le, orderOf_card_pos, pow_orderOf_eq_one _⟩,
    fun ⟨k, le, pos, one⟩ => (orderOf_le_of_pow_eq_one pos one).trans le⟩

theorem ptime_factorName (ht : PTime e t) : PTime e fun a => factorName (r a) (t a) := by
  have product (d : α → ℕ) (m : α → ℕ → ℕ) (hd : PTime e d) (hm : PTime (ext e fun _ => ℕ) fun p => m p.1 p.2) :
      PTime e fun a => ∏ k ∈ range (d a), (C (t a) - X ^ m a k) := by effective
  exact product _ (fun a k => ((Nat.card (K a) : ZMod (r a)) ^ k).val) (ptime_orderOf_card hK hr counts)
    (PTime.pow (.zmod hr.weaken) (ptime_card_zmod hK hr).weaken .var).zmodVal

/-- A function of the factor is summed, if it is a known polynomial `w` in a root of the factor. -/
theorem ptime_sum_cyclotomicFactors {φ : ∀ a, (K a)[X] → K a} {w : ∀ a, (K a)[X]} (hw : PTime e w)
    (value : ∀ a (x : AlgebraicClosure (K a)), IsPrimitiveRoot x (r a) →
      aeval x (w a) = algebraMap (K a) _ (φ a (minpoly (K a) x))) :
    PTime e fun a => ∑ f ∈ cyclotomicFactors (K a) (r a), φ a f := by
  have average (d : α → ℕ) (hd : PTime e d) : PTime e fun a => (d a : K a)⁻¹ * sumAtRootsOfUnity (r a) (w a) := by
    effective
  refine (average _ (ptime_orderOf_card hK hr counts)).congr fun a => ?_
  have := hK.finite a
  have := (counts a).neZero
  rw [← mul_sum_cyclotomicFactors (value a),
    inv_mul_cancel_left₀ (counts a _ orderOf_card_pos (orderOf_le_card_univ.trans (ZMod.card _).le))]

theorem ptime_nodal_cyclotomicFactors (ht : PTime e t) :
    PTime e fun a => nodal (cyclotomicFactors (K a) (r a)) (eval (t a)) := by
  have := hK.finite
  have (a : α) := (counts a).neZero
  have few (a : α) : #(cyclotomicFactors (K a) (r a)) ≤ r a := card_cyclotomicFactors_lt.le
  have count := ptime_sum_cyclotomicFactors (φ := fun _ _ => 1) hK hr counts (PTime.onePolynomial hK) (by simp)
  have hK' := hK.pull _ (ptree_ext (ι := fun _ => ℕ))
  refine ptime_nodal hK (fun a => (counts a).mono (few a)) (ptime_of_cast hK hr counts few (by simpa using count)) ?_
  exact ptime_sum_cyclotomicFactors hK' hr.weaken (fun p => counts p.1)
    (PTime.powPolynomial hK' (ptime_factorName hK hr counts ht).weaken .var) fun p x hx => by
      rw [map_pow, map_pow, aeval_factorName hx]

/-- Raising the roots to the `j`th power is a polynomial in the key. -/
theorem implicitFun_powerRoots (hj : PTime e j) (coprime : ∀ a, ¬r a ∣ j a) (ht : PTime e t)
    (h : ImplicitSet e (fun a => cyclotomicFactors (K a) (r a)) fun a => eval (t a)) :
    ImplicitFun e (fun a => cyclotomicFactors (K a) (r a)) (fun a => eval (t a))
      fun a f => (powerRoots (j a) f).eval (t a) := by
  have := hK.finite
  have hK' := hK.pull _ (ptree_ext (ι := fun _ => ℕ))
  have moment (θ : ∀ a, (K a)[X]) (hθ : PTime e θ) :
      PTime (ext e fun _ => ℕ) fun p => (θ p.1).comp (X ^ j p.1) * θ p.1 ^ p.2 := by effective
  refine h.of_moments (ptime_sum_cyclotomicFactors hK' hr.weaken (fun p => counts p.1)
    (moment _ (ptime_factorName hK hr counts ht)) fun p x hx => ?_)
  have power := hx.pow_of_coprime _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (coprime p.1)).symm
  simp only [map_mul, map_pow, aeval_comp, aeval_X, aeval_factorName hx, aeval_factorName power, powerRoots_minpoly]

omit counts in
/-- In a large field, a number that tells the factors apart is found by trial. -/
theorem exists_factor_names (large : ∀ a, CountsTo (K a) (r a ^ 3)) :
    ∃ t : ∀ a, K a, PTime e t ∧ ImplicitSet e (fun a => cyclotomicFactors (K a) (r a)) fun a => eval (t a) := by
  have counts (a : α) : CountsTo (K a) (r a) := (large a).mono (Nat.le_self_pow three_ne_zero _)
  have := hK.finite
  have (a : α) := (counts a).neZero
  have few (a : α) : #(cyclotomicFactors (K a) (r a)) ≤ r a := card_cyclotomicFactors_lt.le
  have spec (a : α) := separator_spec (large a) (few a) fun f hf => by
    obtain ⟨x, hx, rfl⟩ := mem_cyclotomicFactors.1 hf
    exact (natDegree_minpoly_eq_orderOf hx).trans_le (orderOf_le_card_univ.trans (ZMod.card _).le)
  have hK' := hK.pull _ (ptree_ext (ι := fun _ => ℕ))
  have values := ptime_nodal_cyclotomicFactors hK' hr.weaken (fun p => counts p.1) (PTime.natCast hK'.add hK'.mul .var)
  have ht := PTime.natCast hK.add hK.mul
    (ptime_separator hr spec (PTime.card_of_vanishing (ptime_vanishing_image hK' values)))
  exact ⟨_, ht, hK, fun a => (counts a).mono (few a), fun a => (spec a).2,
    ptime_nodal_cyclotomicFactors hK hr counts ht⟩

end PolynomialFactoring
