import BeyondAlekhnovich.Shortening.Lower

/-!
# Splitting off small Kronecker factors (Lemma 13.6)

Write a pseudorandom family as a polynomial of very high degree in a very short seed, publish encryptions of the
monomials, and lower the degree.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

namespace Shortening
set_option synthInstance.maxSize 2000

/-- One copy of the index `S` for each of `ρ` positions. -/
abbrev positions {z : ℕ} (ρ : ℕ) (S : Index z) : Index (z * ρ) := ⟨fun n => Fin ρ → S n, fun n => by simp [pow_mul]⟩

theorem map_polynomial {κ V W : Type} [Fintype κ] [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W] {N : ℕ}
    (Λ : V →ₗ[F2] W) (coeff : (Fin N → κ) → V) (u : κ → F2) : Λ (polynomial coeff u) = polynomial (fun v => Λ (coeff v)) u := by
  simp only [polynomial, map_sum, map_smul]

theorem degLE_separated {α M J X Y Y' R : Type} [Bits α] [Fintype M] [Finite J] [Finite X] [Finite Y] [Finite Y'] [Finite R]
    {A : α → Fam M (J × X) Y'} {V : α → Fam M R (X × Y)} (hA : DegLE A 1) (hV : DegLE V 1) :
    DegLE (fun x => separated (A x) (V x)) 2 :=
  degLE_family fun j r c => by
    simp only [separated_apply]
    exact degLE_sum_mul (fun ν => degLE_entry hA ν _ _) (fun ν => degLE_entry hV ν _ _) le_rfl

/-- The rewriting rule, with a square public factor that holds the number of the member and the first row digits. -/
theorem separated_family (hard : Assumption) (f w : ℕ) : ∃ μ, ∀ {d x p y : ℕ} (J : Index d) (X : Index x) (R : Index p)
    (Y : Index y), w + 4 ≤ y → p = x + y + f →
      CanLookUniform fun n (A : Fam (Fin (n ^ μ)) (J n × X n) (J n × X n))
        (T : Fam (J n) (X n × R n) (X n × Y n × J n × X n)) => ∃ V F, Thin (1 / (n : ℝ) ^ w) F ∧ T = separated A V + F := by
  obtain ⟨c, rule⟩ := rewriting hard
  refine ⟨c * (f + w + 4 + 1), fun {d x p y} J X R Y large rows => ?_⟩
  obtain ⟨y₀, hy⟩ := Nat.exists_eq_add_of_le large
  refine (rule (f + w + 4) (d + x) (x + y₀) (J.prod X) (J.prod X) R (X.prod Y) (fun _ => Unit) (by omega) (by omega)).map 1 ?_
  filter_upwards [eventually_gt_atTop 0] with n pos
  have pos : (0 : ℝ) < n := by exact_mod_cast pos
  refine ⟨fun A => A, F2.linearMap (.mk' (fun T j r c => T () ((j, r.1), r.2) (c.2.2, c.1, c.2.1)) fun _ _ => rfl),
    degLE_of_affine .id, fun T => ⟨fun _ a b => T a.1.1 (a.1.2, a.2) (b.2.1, b.2.2, b.1), rfl⟩, fun A T form => ?_⟩
  obtain ⟨V, E, rank, eq⟩ := form ()
  refine ⟨V, fun j r c => E ((j, r.1), r.2) (c.2.2, c.1, c.2.1), .of_rows (by positivity)
    ((rank.transpose.submatrix (fun c : X n × Y n × J n × X n => (c.2.2, c.1, c.2.1))
      fun p : J n × X n × R n => ((p.1, p.2.1), p.2.2)).mono (le_of_eq ?_)), funext₃ fun _ _ _ => eq _ _⟩
  simp only [Fintype.card_prod, Index.card, Nat.cast_mul, Nat.cast_pow, hy]
  field_simp
  ring

/-- **Step 1.** A polynomial of any degree `N` with at most `n ^ γ` monomials and separated coefficients. -/
theorem separated_polynomial (hard : Assumption) (f w : ℕ) : ∃ μ γ : ℕ, ∀ N, 0 < N → ∃ k : ℕ → ℕ, PolyBounded k ∧
    (∀ᶠ n in atTop, k n ^ N ≤ n ^ γ) ∧ ∀ {d x p y : ℕ} (J : Index d) (X : Index x) (R : Index p) (Y : Index y),
      w + 4 ≤ y → p = x + y + f →
      CanLookUniform fun n (coeff : (Fin N → Fin (k n)) → Fam (J n) (X n × R n) (X n × Y n × J n × X n)) T =>
        (∀ v, ∃ (A : Fam (Fin (n ^ μ)) (J n × X n) (J n × X n)) (V : Fam (Fin (n ^ μ)) (R n) (X n × Y n)),
          coeff v = separated A V) ∧ ∃ u F, Thin (2 * (1 / (n : ℝ) ^ w)) F ∧ T = polynomial coeff u + F := by
  obtain ⟨μ, family⟩ := separated_family hard f w
  obtain ⟨c, poly⟩ := polynomial_family hard
  refine ⟨μ, c * (μ + f + w + 1), fun N pos => ?_⟩
  obtain ⟨k, bounded, short, poly⟩ := poly (μ + f) w N pos
  refine ⟨k, bounded, short, fun {d x p y} J X R Y large rows => ?_⟩
  have := PolyCard.fin bounded
  have substituted := (family J X R Y large rows).subst (poly (.digits μ) R (X.prod Y) (by omega) (by omega))
    (R := fun n (π : _ × ((Fin N → Fin (k n)) → Fam (Fin (n ^ μ)) (R n) (X n × Y n))) T =>
      ∃ u F, Thin (2 * (1 / (n : ℝ) ^ w)) F ∧ T = polynomial (fun v => separated π.1 (π.2 v)) u + F)
    (fun _ A => separated A) (fun _ V => degLE_separated (degLE_of_affine .id) (.const V)) (.of_forall (by
      rintro n A _ ⟨V, F, thin, rfl⟩
      refine ⟨V, F, rfl, ?_⟩
      rintro coeff _ ⟨u, F', thin', rfl⟩
      have thin' : Thin (1 / (n : ℝ) ^ w) (separated A F') :=
        thin'.kron_along (fun j ν x y => A ν (j, x) y) Prod.snd Prod.fst
          (fun c : X n × Y n × J n × X n => (c.1, c.2.1)) (·.2.2) (by simp [mul_comm]) (by simp [mul_assoc, pow_add])
      exact ⟨u, _, (thin'.add thin).mono (two_mul _).ge, by rw [map_add, map_polynomial, add_assoc]⟩))
  exact substituted.map 2 (.of_forall fun n => ⟨fun π v => separated π.1 (π.2 v), .id,
    degLE_pi.2 fun v => degLE_separated (degLE_of_affine IsAffine.id.fst) (degLE_apply (degLE_of_affine IsAffine.id.snd) v),
    Function.surjective_id, fun π T form => ⟨fun v => ⟨_, _, rfl⟩, form⟩⟩)

/-- If the degree is high enough, the seed is so short that there are at most `n` monomials of degree `ρ`. -/
theorem few_monomials {k n ρ γ : ℕ} (short : k ^ (2 * ρ * (γ + 1)) ≤ n ^ γ) (large : 2 ^ ρ ≤ n) : (k + 1) ^ ρ ≤ n := by
  obtain small | big := le_or_gt k 1
  · exact (Nat.pow_le_pow_left (by omega) _).trans large
  have : (k ^ (2 * ρ)) ^ (γ + 1) ≤ n ^ (γ + 1) := by
    rw [← pow_mul]
    exact short.trans (Nat.pow_le_pow_right ((Nat.two_pow_pos ρ).trans_le large) γ.le_succ)
  refine le_trans ?_ ((Nat.pow_le_pow_iff_left γ.succ_ne_zero).1 this)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

/-- **Lemma 13.6.** A combination of `n` public families, plus families with `N₀` small public Kronecker factors, plus
thin noise, can look uniform. -/
theorem split (hard : Assumption) : ∃ μ₀ : ℕ, ∀ f w N₀ : ℕ, ∃ ρ' : ℕ, ∀ z, ∀ᶠ p in atTop,
    ∀ {d : ℕ} (J : Index d) (S : Index (z + 5)) (R : Index p), ∃ (m : ℕ) (C : Index m), d + p = m + f ∧
      CanLookUniform fun n
        (π : (Fin n → Positioned (N₀ + ρ') (J n) (S n) (R n) (C n)) × Fam (Fin (n ^ μ₀)) (S n) (S n)) T =>
          ∃ ψ T', Splits N₀ ρ' π.2 (1 / (n : ℝ) ^ w) T' ∧ T = combine π.1 ψ + T' := by
  obtain ⟨c, rule⟩ := rewriting hard
  refine ⟨c * (5 + 1), fun f w N₀ => ?_⟩
  obtain ⟨μ, γ, poly⟩ := separated_polynomial hard f (w + 1)
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = μ + γ + (w + 1) := ⟨_, rfl⟩
  refine ⟨ρ', fun z => ?_⟩
  generalize total : N₀ + ρ' = ρ
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * ρ * (γ + 1) := ⟨_, rfl⟩
  obtain ⟨k, bounded, short, poly⟩ := poly N (hN ▸ Nat.mul_pos (by omega) γ.succ_pos)
  have := PolyCard.fin bounded
  filter_upwards [eventually_ge_atTop ((z + 5) * ρ + (w + 1 + 4) + f)] with p large d J S R
  obtain ⟨y, hy⟩ : ∃ y, p = (z + 5) * ρ + y + f := ⟨p - (z + 5) * ρ - f, by omega⟩
  refine ⟨_, (Index.digits y).prod (J.prod (positions ρ S)), by omega, ?_⟩
  -- Steps 1 and 2: the polynomial, and the encryptions of the monomials of its seed.
  have encrypted := (poly J (positions ρ S) R (.digits y) (by omega) hy).encrypt
    (rule 5 (z + 5) z S S S S (fun n => (Fin N → Fin (k n)) × Finset (Fin N)) (by omega) (by omega))
    (R := fun n (π : ((Fin N → Fin (k n)) → Positioned ρ (J n) (S n) (R n) (Fin (n ^ y) × J n × (Fin ρ → S n))) × _) T =>
      (∀ v, ∃ (A : Fam (Fin (n ^ μ)) _ _) (V : _), π.1 v = separated A V) ∧ ∃ u F P,
      Thin (2 * (1 / (n : ℝ) ^ (w + 1))) F ∧ T = polynomial π.1 u + F ∧
      (∀ i, Rewritten π.2.1 ((n : ℝ) ^ (z + 5 + z + 4)) (P i)) ∧ π.2.2 = P + messages u)
    (.of_forall fun n coeff T ⟨sep, u, F, thin, eq⟩ => ⟨messages u, fun U P pads => ⟨sep, u, F, P, thin, eq, pads, rfl⟩⟩)
  -- Steps 3 and 4.
  refine encrypted.map (ρ + 1) ?_
  filter_upwards [short, eventually_ge_atTop (2 ^ ρ), eventually_ge_atTop 1,
    eventually_const_div_le ((2 ^ N) ^ ρ * 2 ^ ρ + 2) w] with n short large one absorb
  have one' : (1 : ℝ) ≤ n := by exact_mod_cast one
  have pos : (0 : ℝ) < n := by linarith
  obtain ⟨Z, degree, splits⟩ := split_polynomial (κ := Fin (k n)) (ζ := Fin n) (ι := Fin (n ^ μ))
    (M := Fin (n ^ (c * (5 + 1)))) (J := J n) (S := S n) (R := R n) (Y := Fin (n ^ y)) (Y' := J n × (Fin ρ → S n)) (N := N)
    (ε := 1 / n) total (by simpa using few_monomials (hN ▸ short) large)
    (by simpa [← pow_mul, ← pow_add] using Nat.pow_le_pow_right one (show (z + 5) * ρ + y ≤ p by omega))
    (by positivity) ((div_le_one pos).2 one')
  refine ⟨fun π => (Z (π.1, π.2.2), π.2.1), .id, degLE_pair (degree.comp_affine (IsAffine.id.fst.prodMk IsAffine.id.snd.snd))
    ((degLE_of_affine IsAffine.id.snd.fst).mono (by omega)), Function.surjective_id, ?_⟩
  rintro ⟨coeff, U, Φ⟩ _ ⟨sep, u, F, P, thin, rfl, pads, rfl : Φ = _⟩
  have rank : (n : ℝ) ^ (z + 5 + z + 4) = 1 / n * Fintype.card (S n × S n) := by
    simp only [Fintype.card_prod, Index.card, Nat.cast_mul, Nat.cast_pow]
    field_simp
    ring
  obtain ⟨ψ, T, hT, eq⟩ := splits u coeff U P sep (rank ▸ pads)
  refine ⟨ψ, T + F, (hT.add (.of_thin thin)).mono (le_trans ?_ absorb), (congrArg (· + F) eq).trans (add_assoc ..)⟩
  have short : (k n : ℝ) ^ N ≤ (n : ℝ) ^ γ := by exact_mod_cast short
  simp only [Fintype.card_fin, Nat.cast_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_right short (by positivity)) le_rfl).trans_eq ?_
  rw [hρ', one_div_pow, pow_add _ (μ + γ), pow_add _ μ]
  field_simp

end Shortening

end BeyondAlekhnovich
