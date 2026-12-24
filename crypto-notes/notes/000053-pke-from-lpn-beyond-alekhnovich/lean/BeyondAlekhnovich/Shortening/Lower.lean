import BeyondAlekhnovich.Shortening.ProductsOfPads
import BeyondAlekhnovich.Shortening.Polynomial

/-!
# A polynomial in an encrypted seed (Lemma 13.6, Steps 3 and 4)

Once the monomials of the seed have been encrypted, a polynomial in the seed is a short combination `Z(ψ)` of public
families, plus products of pads acting on its coefficients. Everything in this file is algebra.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

namespace Shortening
set_option synthInstance.maxSize 2000

variable {ι κ ζ J M S Y Y' R C : Type} {N N₀ ρ ρ' : ℕ} [Fintype κ] [DecidableEq κ] [Fintype ζ] [Fintype J] [Fintype S]
  [DecidableEq S]

/-- The monomials `ψ` of degree at most `ρ` fit into a list of `(k + 1) ^ ρ` bits. -/
theorem exists_monomials (room : (Fintype.card κ + 1) ^ ρ ≤ Fintype.card ζ) :
    ∃ ψ : (κ → F2) → ζ → F2, ∀ f : (κ → F2) → F2, DegLE f ρ → ∃ a : ζ → F2, ∀ u, f u = ∑ i, ψ u i * a i := by
  classical
  choose c hc using fun f : {f : (κ → F2) → F2 // DegLE f ρ} => f.2.exists_tuple
  have rank : RankLE (fun u (f : {f : (κ → F2) → F2 // DegLE f ρ}) => f.1 u) (Fintype.card ζ) :=
    .of_factors (fun u (T : Fin ρ → Option κ) => monVal T u) (fun T f => c f T) (Nat.cast_le.2 (by simpa using room))
      fun u f => (hc f u).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)
  obtain ⟨ψ, a, h⟩ := rank.exists_factors ζ (Nat.floor_natCast _).le
  exact ⟨ψ, fun f hf => ⟨_, fun u => h u ⟨f, hf⟩⟩⟩

/-- The messages: for each word `v` and each set of its letters, their monomial times the identity map. -/
def messages (u : κ → F2) : (Fin N → κ) × Finset (Fin N) → Op S := fun i => monom i.2 (fun t => u (i.1 t)) • identity

/-- **Step 3.** Lemma 13.5, applied to every monomial of the polynomial. -/
theorem lower_polynomial [Finite R] [Finite C] (room : (Fintype.card κ + 1) ^ ρ ≤ Fintype.card ζ) :
    ∃ Z : ((Fin N → κ) → Positioned ρ J S R C) × ((Fin N → κ) × Finset (Fin N) → Op S) → ζ → Positioned ρ J S R C,
      DegLE Z (ρ + 1) ∧ ∀ u, ∃ (ψ : ζ → F2) (q : (Fin N → κ) → (Fin ρ → Finset (Fin N)) → F2), ∀ coeff P,
        polynomial coeff u = combine (Z (coeff, P + messages u)) ψ +
          ∑ v, ∑ τ, q v τ • act (coeff v) (tensor fun t => if τ t = ∅ then 0 else P (v, τ t)) := by
  obtain ⟨c, q, degree, lowered⟩ := monomial_smul_identity (Fin N) S ρ
  obtain ⟨ψ, spans⟩ := exists_monomials room
  choose a ha using fun (v : Fin N → κ) τ =>
    spans (fun u => c τ fun t => u (v t)) ((degree τ).comp_affine (.pi fun t => .apply (v t)))
  refine ⟨fun x i => ∑ v, ∑ τ, a v τ i • act (x.1 v) (tensor fun t => if τ t = ∅ then identity else x.2 (v, τ t)),
    degLE_pi.2 fun i => DegLE.sum _ fun v _ => DegLE.sum _ fun τ _ => ?_,
    fun u => ⟨ψ u, fun v τ => q τ fun t => u (v t), fun coeff P => ?_⟩⟩
  · refine (degLE_act_tensor (degLE_apply (degLE_of_affine IsAffine.id.fst) v) fun t => ?_).const_smul (a v τ i)
    by_cases empty : τ t = ∅
    · exact (DegLE.const identity).congr fun _ => ite_eq_left empty
    · exact (degLE_apply (degLE_of_affine IsAffine.id.snd) (v, τ t)).congr fun _ => ite_eq_right empty
  simp only [polynomial, combine, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have encrypted (A : Finset (Fin N)) : (if A = ∅ then identity else (P + messages u : _ → Op S) (v, A)) =
      (if A = ∅ then 0 else P (v, A)) + monom A (fun t => u (v t)) • identity := by
    by_cases empty : A = ∅ <;> simp [empty, messages, monom]
  have := congrArg (act (coeff v)) (lowered (fun t => u (v t)) (fun A => if A = ∅ then 0 else P (v, A)) (ite_eq_left rfl))
  simp only [map_add, map_sum, map_smul, act_identity, ha] at this
  rw [this, Finset.sum_comm]
  simp only [encrypted, Finset.sum_smul, mul_smul]

/-- **Steps 3 and 4 together,** for separated coefficients and for pads that come from the rewriting rule. -/
theorem split_polynomial [Fintype ι] [Fintype M] [Fintype R] [Fintype Y] [Fintype Y'] (total : N₀ + ρ' = ρ)
    (room : (Fintype.card κ + 1) ^ ρ ≤ Fintype.card ζ)
    (tall : Fintype.card (Fin ρ → S) * Fintype.card Y ≤ Fintype.card R) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ Z : ((Fin N → κ) → Positioned ρ J S R (Y × Y')) × ((Fin N → κ) × Finset (Fin N) → Op S) →
        ζ → Positioned ρ J S R (Y × Y'),
      DegLE Z (ρ + 1) ∧ ∀ u coeff (U : Fam M S S) P,
        (∀ v, ∃ (A : Fam ι (J × (Fin ρ → S)) Y') (V : Fam ι R ((Fin ρ → S) × Y)), coeff v = separated A V) →
        (∀ i, Rewritten U (ε * Fintype.card (S × S)) (P i)) → ∃ ψ T,
          Splits N₀ ρ' U (Fintype.card κ ^ N * ((2 ^ N) ^ ρ * (2 ^ ρ * (ε ^ ρ' * Fintype.card ι)))) T ∧
          polynomial coeff u = combine (Z (coeff, P + messages u)) ψ + T := by
  obtain ⟨Z, degree, lower⟩ := lower_polynomial (N := N) (J := J) (S := S) (R := R) (C := Y × Y') room
  refine ⟨Z, degree, fun u coeff U P sep pads => ?_⟩
  obtain ⟨ψ, q, eq⟩ := lower u
  have each (v : Fin N → κ) (τ : Fin ρ → Finset (Fin N)) : Splits N₀ ρ' U (2 ^ ρ * (ε ^ ρ' * Fintype.card ι))
      (q v τ • act (coeff v) (tensor fun t => if τ t = ∅ then 0 else P (v, τ t))) := by
    obtain ⟨A, V, hv⟩ := sep v
    rw [hv]
    refine .smul (by positivity) (splits_act total tall h0 h1 A V fun t => ?_) _
    split_ifs
    · exact ⟨0, 0, .zero (by positivity), by simp⟩
    · exact pads _
  exact ⟨ψ, _, (Splits.sum fun v => Splits.sum (each v)).mono (by simp), eq coeff P⟩

end Shortening

end BeyondAlekhnovich
