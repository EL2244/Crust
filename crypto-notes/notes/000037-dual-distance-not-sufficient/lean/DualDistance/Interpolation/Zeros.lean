import DualDistance.Interpolation.Weights
import Shared.Algebra.MvPolynomial.FiniteField

/-!
# A function has no more zeros than its weight

If the leading term of `f` has weight `c`, then `c` elements span everything modulo `f`, and so they span the functions
on its zeros.
-/

namespace DualDistance
open Filtration Finset Submodule
variable {F : Type} [Field F] {r : ℕ}

/-- Modulo an element of leading weight `c`, the lightest element in each class of weights modulo `c` is enough. -/
theorem HasLeadingWeight.exists_spanning {R : Type} [CommRing R] [Algebra F R] {t w f : R} {c : ℕ}
    (hf : HasLeadingWeight F r t w f c) (h : OnCurve r t w) (hr : 2 ≤ r) :
    ∃ lightest : Fin c → R, ∀ U : Submodule F R,
      (∀ ρ, lightest ρ ∈ U) → (∀ g, g * f ∈ U) → ∀ n : ℕ, weightIn F r t w (n - 1) ≤ U := by
  classical
  have (ρ : Fin c) : ∃ lightest : R, ∀ g n, HasLeadingWeight F r t w g n → n % c = ρ →
      ∃ k, HasLeadingWeight F r t w (lightest * f ^ k) n := by
    by_cases some : ∃ n, n % c = ρ ∧ ∃ g, HasLeadingWeight F r t w g n
    · obtain ⟨class₀, g₀, hg₀⟩ := Nat.find_spec some
      refine ⟨g₀, fun g n hg hn => ?_⟩
      have le := Nat.find_min' some ⟨hn, g, hg⟩
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' le).1 (class₀.trans hn.symm)
      exact ⟨k, by simpa only [← hk, Nat.add_sub_cancel' le] using hg₀.mul (hf.pow k)⟩
    · exact ⟨0, fun g n hg hn => absurd ⟨n, hn, g, hg⟩ some⟩
  choose lightest spec using this
  refine ⟨lightest, fun U mem multiples n => ?_⟩
  induction n with
  | zero => simp [weightIn_neg_one]
  | succ n ih =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    refine weightIn_le_of_leading ih fun i j hn => ?_
    have leading : HasLeadingWeight F r t w (t ^ i * w ^ j) n := hasLeadingWeight_monomial hn
    obtain ⟨g, hg, hU⟩ : ∃ g, HasLeadingWeight F r t w g n ∧ g ∈ U := by
      obtain rfl | pos := c.eq_zero_or_pos
      · exact ⟨_, leading.mul hf, multiples _⟩
      obtain ⟨_ | k, hk⟩ := spec ⟨n % c, n.mod_lt pos⟩ _ n leading rfl
      · exact ⟨_, hk, by simpa using mem _⟩
      · exact ⟨_, hk, by rw [pow_succ, ← _root_.mul_assoc]; exact multiples _⟩
    exact hg.weightIn_le h hr ih hU (monomial_mem_ofPair hn.le)

namespace Curve

theorem onCurve_t_w : OnCurve r (Curve.t : Curve F r → F) Curve.w := funext Curve.onCurve

variable [Fintype F]

/-- Every function on the curve is a polynomial. -/
theorem exists_mem_weight (f : Curve F r → F) : ∃ n : ℕ, f ∈ weight F r n := by
  classical
  obtain ⟨P, -, hP⟩ := hasDegreeLE_card fun x : Fin 2 → F => if h : OnCurve r (x 0) (x 1) then f ⟨_, _, h⟩ else 0
  let x (i : Fin 2) (p : Curve F r) : F := ![p.t, p.w] i
  have values (p) : MvPolynomial.aeval x P p = MvPolynomial.eval ![p.t, p.w] P :=
    MvPolynomial.comp_aeval_apply (f := x) (Pi.evalAlgHom F _ p) P
  have x_mem : ∀ i, x i ∈ weight F r (r + 1) :=
    Fin.forall_fin_two.2 ⟨(weight F r).mono (a := Curve.t) left_mem_ofPair (by simp), right_mem_ofPair (y := Curve.w)⟩
  refine ⟨P.totalDegree * (r + 1), ?_⟩
  rw [show f = MvPolynomial.aeval x P from funext fun p => by simp [values, ← hP, p.onCurve]]
  exact_mod_cast (weight F r).aeval_mem P x_mem (by positivity)

/-- **Lemma 4.1(a).** A nonzero function of weight at most `c` has at most `c` zeros. -/
theorem card_zeros_le [SquareField F r] [DecidableEq F] {f : Curve F r → F} {c : ℕ} (hf : f ∈ weight F r c)
    (ne : f ≠ 0) : #{p | f p = 0} ≤ c := by
  have hr := SquareField.two_le F
  obtain ⟨n, hn, leading⟩ := onCurve_t_w.exists_hasLeadingWeight (F := F) hr ne (c := c + 1) (by simpa using hf)
  obtain ⟨lightest, spans⟩ := leading.exists_spanning onCurve_t_w hr
  let onZeros := LinearMap.funLeft F F (Subtype.val : {p // f p = 0} → Curve F r)
  let U := span F (Set.range fun ρ => onZeros (lightest ρ))
  have mem (ρ) : onZeros (lightest ρ) ∈ U := subset_span (Set.mem_range_self ρ)
  have all : U = ⊤ := eq_top_iff'.2 fun g => by
    obtain ⟨g, rfl⟩ : ∃ g', onZeros g' = g := LinearMap.funLeft_surjective_of_injective F F _ Subtype.val_injective g
    obtain ⟨k, hk⟩ := exists_mem_weight g
    refine spans (U.comap onZeros) mem (fun g => ?_) (k + 1) (by simpa using hk)
    rw [mem_comap, show onZeros (g * f) = 0 from funext fun p => mul_eq_zero_of_right _ p.2]
    exact zero_mem _
  have := finrank_le_of_span_eq_top all
  rw [Module.finrank_pi, Fintype.card_subtype, Fintype.card_fin] at this
  omega

end Curve
end DualDistance
