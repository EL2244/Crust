import Mathlib
open Finset Polynomial
namespace ScalarFoldAlgebra

/-- Divisibility: n z_r = g z_a and g a unit modulo every prime dividing n give ONE
integral w with z_a = n w, z_r = g w (any commutative ring, any module). -/
theorem unit_divisibility {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (n : ℤ) (hn : n ≠ 0) (g : R)
    (hg : ∀ l : ℕ, l.Prime → (l:ℤ) ∣ n → IsCoprime (l:R) g) (za zr : M) (h : (n:R) • zr = g • za) :
    ∃ w, za = (n:R) • w ∧ zr = g • w := by
  have nat : ∀ k : ℕ, k ≠ 0 → (k:ℤ) ∣ n → IsCoprime (k:R) g := by
    intro k
    induction k using induction_on_primes with
    | zero => simp
    | one => intro _ _; simpa using isCoprime_one_left
    | prime_mul p a hp ih =>
      intro h0 hd
      push_cast at hd ⊢
      exact (hg p hp (Dvd.dvd.trans (dvd_mul_right _ _) hd)).mul_left
        (ih (by rintro rfl; simp at h0) (Dvd.dvd.trans (dvd_mul_left _ _) hd))
  have c1 := nat n.natAbs (by simpa using hn) (by simp)
  have c : IsCoprime (n:R) g := by
    rcases Int.natAbs_eq n with e | e <;> rw [e]
    · rwa [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast]; exact c1.neg_left
  obtain ⟨a, b, hab⟩ := c
  refine ⟨a • za + b • zr, ?_, ?_⟩
  · rw [smul_add, smul_comm _ b, h, smul_smul, smul_smul, ← add_smul, mul_comm, hab, one_smul]
  · rw [smul_add, smul_comm _ a, ← h, smul_smul, smul_smul, ← add_smul, mul_comm g, hab, one_smul]


lemma coprime_mod (p' l : ℕ) (hp' : p'.Prime) (hp : (2 * p' + 1).Prime) [hl : Fact l.Prime]
    (hlt : l < 2 * p' + 1) (g : (ZMod l)[X]) (g0 : g ≠ 0) (hd : g.natDegree < p') :
    IsCoprime g (cyclotomic (2 * p' + 1) (ZMod l)) := by
  classical
  refine isCoprime_of_irreducible_dvd (fun h => g0 h.1) fun P hP h1 h2 => ?_
  have hc : l.Coprime (2 * p' + 1) := (Nat.coprime_primes hl.out hp).2 hlt.ne
  have hdeg := natDegree_of_dvd_cyclotomic_of_irreducible (f := 1) (by simp) hc h2 hP
  have := Fact.mk hp
  set u := ZMod.unitOfCoprime _ (hc.pow_left 1) with hu
  have hle := natDegree_le_of_dvd h1 g0
  have dv : orderOf u ∣ 2 * p' := by
    have := orderOf_dvd_card (x := u)
    rwa [ZMod.card_units, Nat.add_sub_cancel] at this
  have pos : 0 < orderOf u := orderOf_pos u
  have nd : ¬ p' ∣ orderOf u := fun h => by have := Nat.le_of_dvd pos h; omega
  have d2 : orderOf u ∣ 2 := ((hp'.coprime_iff_not_dvd.2 nd).symm).dvd_of_dvd_mul_right dv
  have e : ((l : ZMod (2 * p' + 1)))^2 = 1 := by
    have := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.1 d2)
    simpa [hu] using this
  have l2 := hl.out.two_le
  have p2 := hp'.two_le
  rcases mul_self_eq_one_iff.1 (by rwa [sq] at e : (l : ZMod (2 * p' + 1)) * l = 1) with h | h
  · have : ((l - 1 : ℕ) : ZMod (2 * p' + 1)) = 0 := by rw [Nat.cast_sub (by omega), h]; simp
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 this); omega
  · have : ((l + 1 : ℕ) : ZMod (2 * p' + 1)) = 0 := by push_cast; rw [h]; simp
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 this)
    rcases hl.out.eq_two_or_odd with h | h <;> omega

/-- Units: p = 2p'+1 a safe prime, g of degree < p' with a coefficient ±1:
g(ζ) is a unit modulo every prime l < p. -/
theorem cyclotomic_unit {R : Type*} [CommRing R] (p' l : ℕ) (hp' : p'.Prime) (hp : (2 * p' + 1).Prime)
    (hl : l.Prime) (hlt : l < 2 * p' + 1) (ζ : R) (hζ : aeval ζ (cyclotomic (2 * p' + 1) ℤ) = 0)
    (g : ℤ[X]) (hd : g.natDegree < p') (i : ℕ) (hi : g.coeff i = 1 ∨ g.coeff i = -1) :
    IsCoprime (l:R) (aeval ζ g) := by
  have := Fact.mk hl
  let f := Int.castRingHom (ZMod l)
  have g0 : g.map f ≠ 0 := fun h => by
    have := congrArg (coeff · i) h
    rcases hi with hi | hi <;> simp [hi] at this
  obtain ⟨a, b, hab⟩ := coprime_mod p' l hp' hp hlt _ g0 (lt_of_le_of_lt natDegree_map_le hd)
  obtain ⟨a, rfl⟩ := map_surjective f (ZMod.ringHom_surjective f) a
  obtain ⟨b, rfl⟩ := map_surjective f (ZMod.ringHom_surjective f) b
  have z : (1 - (a * g + b * cyclotomic (2 * p' + 1) ℤ)).map f = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_cyclotomic, hab]; simp
  obtain ⟨w, hw⟩ : C (l:ℤ) ∣ 1 - (a * g + b * cyclotomic (2 * p' + 1) ℤ) := by
    rw [C_dvd_iff_dvd_coeff]; intro k
    have := congrArg (coeff · k) z
    simp only [coeff_map, coeff_zero] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  have := congrArg (aeval ζ) hw
  simp only [map_sub, map_add, map_mul, map_one, hζ, mul_zero, add_zero, map_natCast] at this
  exact ⟨aeval ζ w, aeval ζ a, by linear_combination -this⟩


/-- The cross terms ("garbage terms") can be canceled, as in Lemma D1. With distinct digit vectors in [0,m), Λ divisible by 1..m-1: every symmetric
off-diagonal part ΛQ is Σ_r (w_i u_ij + w_j u_ji) with antisymmetric (zero-diagonal) u^r. -/
theorem garbage {I ρ : Type*} [Fintype ρ] (m Λ : ℤ) (w : ρ → I → ℤ) (hw : ∀ r i, 0 ≤ w r i ∧ w r i < m)
    (inj : ∀ i j, i ≠ j → ∃ r, w r i ≠ w r j) (hΛ : ∀ d, 0 < d → d < m → d ∣ Λ)
    (Q : I → I → ℤ) (hQ : ∀ i j, Q i j = Q j i) :
    ∃ u : ρ → I → I → ℤ, (∀ r i j, u r i j = -u r j i) ∧
      ∀ i j, i ≠ j → ∑ r, (w r i * u r i j + w r j * u r j i) = Λ * Q i j := by
  classical
  let e := Fintype.equivFin ρ
  let first : ρ → I → I → Prop := fun r i j => w r i ≠ w r j ∧ ∀ s, w s i ≠ w s j → e r ≤ e s
  have sym : ∀ r i j, first r i j ↔ first r j i := fun r i j => by simp only [first, ne_comm]
  let u : ρ → I → I → ℤ := fun r i j => if first r i j then Λ / (w r i - w r j) * Q i j else 0
  have anti : ∀ r i j, u r i j = -u r j i := fun r i j => by
    simp only [u, sym r j i]
    split_ifs
    · rw [← neg_sub (w r i), Int.ediv_neg, hQ j i]; ring
    · simp
  refine ⟨u, anti, fun i j hij => ?_⟩
  obtain ⟨r, hr, hm⟩ := exists_min_image (univ.filter fun r => w r i ≠ w r j) e
    (by obtain ⟨r, h⟩ := inj i j hij; exact ⟨r, by simpa using h⟩)
  have fr : first r i j := ⟨by simpa using hr, fun s hs => hm s (by simpa using hs)⟩
  rw [sum_eq_single r]
  · rw [anti r j i]; simp only [u, if_pos fr]
    have : w r i - w r j ∣ Λ := (abs_dvd _ _).1 (hΛ _ (abs_pos.2 (sub_ne_zero.2 fr.1))
      (by have := hw r i; have := hw r j; rw [abs_lt]; omega))
    linear_combination Q i j * Int.mul_ediv_cancel' this
  · intro s _ hs
    have : ¬ first s i j := fun h => hs (e.injective (le_antisymm (h.2 r fr.1) (fr.2 s h.1)))
    rw [anti s j i]; simp [u, this]
  · simp

end ScalarFoldAlgebra
#print axioms ScalarFoldAlgebra.unit_divisibility
#print axioms ScalarFoldAlgebra.cyclotomic_unit
#print axioms ScalarFoldAlgebra.garbage
