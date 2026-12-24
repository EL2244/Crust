import Shared.Algebra.Polynomial.Roots

/-!
# General algebra for the curve

Power sums of the reciprocals of roots, and two facts about actions of finite groups.
-/

noncomputable section

namespace DeterminantPCP.Curve

open Finset

open Polynomial in
/-- **Newton's identities**, for the reciprocals of the roots of `Q`. They are the expansion of `Q' / Q` at zero. -/
theorem newton {R : Type} [CommRing R] [IsDomain R] {Q : R[X]} {s : Finset R} (roots : ∀ v ∈ s, Q.eval v = 0)
    (degree : Q.natDegree ≤ #s) (units : ∀ v ∈ s, IsUnit v) (e : ℕ) :
    (derivative Q).coeff e = -∑ i ∈ range (e + 1), Q.coeff i * ∑ v ∈ s, Ring.inverse v ^ (e + 1 - i) := by
  classical
  obtain ⟨c, factored⟩ : ∃ c, Q = C c * ∏ v ∈ s, (X - C v) :=
    ⟨_, eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C (fun v => v) s)
      (prod_X_sub_C_dvd_of_eval_eq_zero roots)
      (by rw [natDegree_prod_of_monic _ _ fun v _ => monic_X_sub_C v]; simpa using degree)⟩
  have quotient {v : R} (hv : v ∈ s) {P : R[X]} (h : Q = (X - C v) * P) (e : ℕ) :
      P.coeff e = -∑ i ∈ range (e + 1), Q.coeff i * Ring.inverse v ^ (e + 1 - i) := by
    have cancel := Ring.inverse_mul_cancel v (units v hv)
    induction e with
    | zero =>
      have : Q.coeff 0 = -v * P.coeff 0 := by simp [h]
      rw [sum_range_one, this]
      linear_combination -P.coeff 0 * cancel
    | succ e ih =>
      have shift : ∑ i ∈ range (e + 1), Q.coeff i * Ring.inverse v ^ (e + 1 + 1 - i) = -P.coeff e * Ring.inverse v := by
        rw [ih, neg_neg, sum_mul]
        exact sum_congr rfl fun i hi => by rw [Nat.succ_sub (mem_range.1 hi).le, pow_succ, mul_assoc]
      rw [sum_range_succ, shift, h, coeff_X_sub_C_mul, Nat.add_sub_cancel_left]
      linear_combination -P.coeff (e + 1) * cancel
  have leibniz : derivative Q = ∑ v ∈ s, C c * ∏ v' ∈ s.erase v, (X - C v') := by
    simp [factored, derivative_prod_finset, mul_sum]
  simp only [mul_sum]
  rw [leibniz, finsetSum_coeff, sum_comm, ← sum_neg_distrib]
  exact sum_congr rfl fun v hv => quotient hv (by rw [factored, ← mul_prod_erase s _ hv, mul_left_comm]) e

section Groups

variable {G : Type} [Group G] [Fintype G]

/-- A set on which a group acts freely is the union of the translates of some representatives. -/
theorem exists_representatives {α M : Type} [MulAction G α] [AddCommMonoid M] (S : Finset α)
    (stable : ∀ σ : G, ∀ p ∈ S, σ • p ∈ S) (free : ∀ σ : G, ∀ p ∈ S, σ • p = p → σ = 1) (f : α → M) :
    ∃ R ⊆ S, ∑ σ : G, ∑ p ∈ R, f (σ • p) = ∑ p ∈ S, f p := by
  classical
  obtain ⟨rep, same, reaches⟩ : ∃ rep : α → α, (∀ (σ : G) p, rep (σ • p) = rep p) ∧ ∀ p, ∃ σ : G, σ • p = rep p :=
    ⟨fun p => (Quotient.mk (MulAction.orbitRel G α) p).out,
      fun σ p => congrArg Quotient.out (Quotient.sound (s := MulAction.orbitRel G α) ⟨σ, rfl⟩),
      fun p => Quotient.mk_out (s := MulAction.orbitRel G α) p⟩
  refine ⟨{p ∈ S | rep p = p}, filter_subset _ _, ?_⟩
  rw [← sum_product']
  refine sum_bij (fun x _ => x.1 • x.2) (fun x hx => ?_) ?_ (fun p hp => ?_) fun _ _ => rfl
  · exact stable _ _ (mem_filter.1 (mem_product.1 hx).2).1
  · rintro ⟨σ, p⟩ hp ⟨τ, p'⟩ hp' (h : σ • p = τ • p')
    simp only [mem_product, mem_univ, mem_filter, true_and] at hp hp'
    obtain rfl : p = p' := by rw [← hp.2, ← same σ, h, same, hp'.2]
    rw [inv_mul_eq_one.1 (free (τ⁻¹ * σ) p hp.1 (by rw [mul_smul, h, inv_smul_smul]))]
  · obtain ⟨σ, hσ⟩ := reaches p
    exact ⟨(σ⁻¹, σ • p), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨stable σ p hp, (same σ p).trans hσ.symm⟩⟩,
      inv_smul_smul σ p⟩

/-- In characteristic 2, **the conjugates of some elements under a 2-group are linearly independent as soon as their
traces are.** Here `b (a, σ)` stands for the conjugate by `σ` of the element number `a`, and `stable` says that the group
keeps linear relations. The reason is that a 2-group acting on a nonzero space of relations fixes a nonzero one. -/
theorem linearIndependent_of_traces {k V A : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [Fintype A]
    (hG : IsPGroup 2 G) (b : A × G → V)
    (stable : ∀ (c : A × G → k) τ, ∑ p, c p • b p = 0 → ∑ p, c p • b (p.1, τ * p.2) = 0)
    (traces : LinearIndependent k fun a => ∑ σ, b (a, σ)) : LinearIndependent k b := by
  refine Fintype.linearIndependent_iff.2 fun c hc => congrFun (?_ : c = 0)
  by_contra nonzero
  have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  let := ZMod.algebra k 2
  let move (τ : G) (c : A × G → k) : A × G → k := fun p => c (p.1, τ⁻¹ * p.2)
  let T := Submodule.span (ZMod 2) (Set.range fun τ => move τ c)
  have closed {d : A × G → k} (hd : d ∈ T) : ∑ p, d p • b p = 0 ∧ ∀ τ, move τ d ∈ T := by
    induction hd using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨σ, rfl⟩ := h
      refine ⟨?_, fun τ => Submodule.subset_span ⟨τ * σ, by simp [move, mul_assoc]⟩⟩
      rw [← stable c σ hc, ← ((Equiv.refl A).prodCongr (Equiv.mulLeft σ)).sum_comp]
      exact sum_congr rfl fun ⟨a, ρ⟩ _ => by simp [move]
    | zero => exact ⟨by simp, fun _ => T.zero_mem⟩
    | add _ _ _ _ h h' => exact ⟨by simp [add_smul, sum_add_distrib, h.1, h'.1], fun τ => T.add_mem (h.2 τ) (h'.2 τ)⟩
    | smul a _ _ h =>
      refine ⟨?_, fun τ => T.smul_mem a (h.2 τ)⟩
      obtain rfl | rfl := bit a <;> simp [h.1]
  let : MulAction G T :=
    { smul τ d := ⟨move τ d, (closed d.2).2 τ⟩
      one_smul d := Subtype.ext (show move 1 d = d by simp [move])
      mul_smul σ τ d := Subtype.ext (show move (σ * τ) d = move σ (move τ d) by simp [move, mul_assoc]) }
  have : Module.Finite (ZMod 2) T := .span_of_finite _ (Set.finite_range _)
  have : Finite T := Module.finite_of_finite (ZMod 2)
  have even : 2 ∣ Nat.card T := by
    let c' : T := ⟨c, Submodule.subset_span ⟨1, by simp [move]⟩⟩
    have order : addOrderOf c' = 2 := addOrderOf_eq_prime (Subtype.ext (funext fun p => CharTwo.two_nsmul (c p)))
      fun h => nonzero (congrArg Subtype.val h)
    simpa only [order] using addOrderOf_dvd_natCard c'
  -- The number of fixed relations is even too, so zero is not the only one.
  obtain ⟨d, fixed, hd⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point T even (a := 0) fun _ => rfl
  have constant (a σ) : d.val (a, σ) = d.val (a, 1) := by
    simpa [move] using (congrFun (show move σ d = d from congrArg Subtype.val (fixed σ)) (a, σ)).symm
  have vanishes := Fintype.linearIndependent_iff.1 traces (fun a => d.val (a, 1)) (by
    rw [← (closed d.2).1, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => smul_sum.trans (sum_congr rfl fun σ _ => by rw [constant a σ]))
  exact hd.symm (Subtype.ext (funext fun ⟨a, σ⟩ => (constant a σ).trans (vanishes a)))

end Groups

end DeterminantPCP.Curve
