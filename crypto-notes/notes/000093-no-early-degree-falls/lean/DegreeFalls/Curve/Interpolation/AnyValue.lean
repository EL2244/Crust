import DegreeFalls.Curve.Interpolation.Degrees

/-!
# From generic values to any value

The Horace method extends solutions from the hyperplanes `v = a` for generic `a`. By partial fractions, solutions then
extend from every hyperplane `v = ξ` that carries no extra condition. This ends the proof of Proposition 6.4.
-/

namespace DegreeFalls.Curve
open Finset Function

variable {K V : Type} [Field K] [DecidableEq V]

open Lagrange in
/-- On a finite set `B`, every function is a sum of partial fractions with poles in any given infinite set. This is the
barycentric form of Lagrange's formula. -/
theorem exists_partial_fractions {T : Set K} (hT : T.Infinite) (B : Finset K) (f : K → K) :
    ∃ (A : Finset K) (c : K → K), ↑A ⊆ T \ B ∧ ∀ s ∈ B, f s = ∑ a ∈ A, c a / (s - a) := by
  classical
  obtain ⟨A, sub, card⟩ := (hT.sdiff B.finite_toSet).exists_subset_card_eq #B
  obtain ⟨q, deg, agrees⟩ :=
    Polynomial.exists_mem_degreeLT_eval_eq (s := B) (Set.injOn_id _) fun s => (nodal A id).eval s * f s
  refine ⟨A, fun a => nodalWeight A id a * q.eval a, sub, fun s hs => ?_⟩
  have ne (a) (ha : a ∈ A) : s ≠ id a := ne_of_mem_of_not_mem hs (sub ha).2
  have barycentric := eval_interpolate_not_at_node (fun a => q.eval (id a)) ne
  rw [← eq_interpolate (Set.injOn_id _) (card ▸ Polynomial.mem_degreeLT.1 deg)] at barycentric
  rw [mul_left_cancel₀ (eval_nodal_not_at_node ne) ((agrees s hs).symm.trans barycentric)]
  exact sum_congr rfl fun a _ => by rw [id, mul_right_comm, div_eq_mul_inv]

/-- Let `Z` depend on the variable `v` only through the finitely many values `B`. If solutions extend from infinitely
many hyperplanes `v = a`, then they extend from `v = ξ` for every `ξ` outside `B`. -/
theorem Extends.of_infinite {e : V → ℕ} {Z : Set (V → K)} {v : V} {B : Finset K} {T : Set K} (hT : T.Infinite)
    (lines : ∀ η ∈ Z, η v ∉ B → ∀ a, update η v a ∈ Z) (generic : ∀ a ∈ T, Extends e Z {η | η v = a}) {ξ : K}
    (hξ : ξ ∉ B) : Extends e Z {η | η v = ξ} := by
  have : Infinite K := Set.infinite_univ_iff.1 (hT.mono (Set.subset_univ T))
  intro Ψ deg vanishes
  -- Copy `Ψ` to all the parallel hyperplanes, and extend it from the generic ones.
  let Ψ₀ (η : V → K) := Ψ (update η v ξ)
  have deg₀ : DegreesLE e Ψ₀ := (deg.fix v ξ).mono fun w => by by_cases hw : w = v <;> simp [hw]
  have vanishes₀ (η) (hη : η ∈ Z) (hv : η v ∉ B) : Ψ₀ η = 0 := vanishes _ (lines η hη hv ξ) (by simp)
  have along (η : V → K) (a : K) : Ψ₀ (update η v a) = Ψ₀ η := congrArg Ψ (update_idem a ξ η)
  have at_ξ (η : V → K) (hη : η v = ξ) : Ψ₀ η = Ψ η := congrArg Ψ (hη ▸ update_eq_self v η)
  choose! F deg_F zero_F agrees using fun a (ha : a ∈ T \ B) =>
    generic a ha.1 Ψ₀ deg₀ fun η hη (hv : η v = a) => vanishes₀ η hη (hv ▸ ha.2)
  choose! G deg_G quotient zero_G using fun a ha => (deg₀.sub (deg_F a ha)).exists_quotient v {a}
  have root (a) (ha : a ∈ T \ B) (η : V → K) : ∀ b ∈ ({a} : Finset K), Ψ₀ (update η v b) - F a (update η v b) = 0 := by
    simp [agrees a ha _ (update_self v a η)]
  obtain constant | positive := Nat.eq_zero_or_pos (e v)
  · -- Nothing depends on `v`, so any one of these extensions will do.
    obtain ⟨a, ha⟩ := (hT.sdiff B.finite_toSet).nonempty
    refine ⟨F a, deg_F a ha, zero_F a ha, fun η hη => ?_⟩
    have := (deg₀.sub (deg_F a ha) v η).eq_zero (by simp [constant]) (root a ha η) (η v)
    rw [update_eq_self] at this
    exact (sub_eq_zero.1 this).symm.trans (at_ξ η hη)
  -- On `Z`, the quotient `G a` equals `Ψ₀ / (v - a)`. So a combination of the quotients equals `Ψ₀ / (v - ξ)` there.
  obtain ⟨A, c, sub, fractions⟩ := exists_partial_fractions hT B fun s => (s - ξ)⁻¹
  refine ⟨fun η => Ψ₀ η - (η v - ξ) * ∑ a ∈ A, c a * G a η, deg₀.sub ?_, fun η hη => ?_,
    fun η (hη : η v = ξ) => by simp [hη, at_ξ η hη]⟩
  · refine ((DegreeLE.degreesLE (degreeLE_id.sub (.const ξ)) v).mul
      (.sum (e := update e v (e v - 1)) fun a ha => (deg_G a (sub ha)).const_mul (c a))).mono fun w => ?_
    by_cases hw : w = v
    · simp only [hw, ite_true, update_self]
      omega
    · simp [hw]
  by_cases hv : η v ∈ B
  · have value (a) (ha : a ∈ A) : c a * G a η = c a / (η v - a) * Ψ₀ η := by
      have eq := quotient a (sub ha) η (root a (sub ha) η)
      rw [zero_F a (sub ha) η hη, sub_zero, prod_singleton] at eq
      rw [eq, ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.2 (ne_of_mem_of_not_mem hv (sub ha).2))]
    change Ψ₀ η - (η v - ξ) * ∑ a ∈ A, c a * G a η = 0
    rw [sum_congr rfl value, ← sum_mul, ← fractions _ hv,
      mul_inv_cancel_left₀ (sub_ne_zero.2 (ne_of_mem_of_not_mem hv hξ)), sub_self]
  · have value (a) (ha : a ∈ A) : c a * G a η = 0 := mul_eq_zero_of_right _ <| zero_G a (sub ha) η fun b => by
      rw [along, vanishes₀ η hη hv, zero_F a (sub ha) _ (lines η hη hv b), sub_self]
    simp only [sum_eq_zero value, vanishes₀ η hη hv, mul_zero, sub_self]

end DegreeFalls.Curve
