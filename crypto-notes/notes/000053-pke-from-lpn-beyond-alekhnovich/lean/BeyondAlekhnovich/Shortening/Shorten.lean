import BeyondAlekhnovich.Shortening.Split
import BeyondAlekhnovich.Shortening.Differences

/-!
# Shortening a family (Proposition 13.2)

Lemma 13.6 leaves a constant number of terms `U_I(Γ)`. They are removed one at a time: substitute a polynomial in a new
seed for `Γ`, publish the encrypted seed, and add the polynomial's value on the ciphertexts.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

set_option synthInstance.maxSize 2000

namespace Shortening

/-- **Step 2.** Nearly square one-time pads are cheap: the number `n ^ μ` of their Kronecker products does not depend on
the number `n ^ d` of members. -/
theorem square_pads (hard : Assumption) (b w : ℕ) : ∃ μ, ∀ {d : ℕ} (J : Index d) (S : Index (d + w + 5)) (B : ℕ → Type)
    [∀ n, Fintype (B n)] [PolyCard B], (∀ᶠ n in atTop, Fintype.card (B n) ≤ n ^ b) →
      CanLookUniform fun n (G : Fam (Fin (n ^ μ)) (J n) (S n)) (P : J n × S n → S n × J n × B n → F2) =>
        Rewritten G (1 / (n : ℝ) ^ w * Fintype.card (J n × S n)) P := by
  obtain ⟨c, rule⟩ := rewriting hard
  refine ⟨c * (b + w + 5 + 1), fun {d} J S B _ _ few => ?_⟩
  refine (rule (b + w + 5) d d J S S (J.prod (.digits b)) (fun _ => Unit) (by omega) (by omega)).map 1 ?_
  filter_upwards [few, eventually_ge_atTop 1] with n few one
  have one : (1 : ℝ) ≤ n := by exact_mod_cast one
  have pos : (0 : ℝ) < n := by linarith
  obtain ⟨e⟩ : Nonempty (B n ↪ Fin (n ^ b)) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  let column : S n × J n × B n ↪ S n × J n × Fin (n ^ b) :=
    ⟨fun y => (y.1, y.2.1, e y.2.2), fun _ _ h => by simpa [Prod.ext_iff, e.injective.eq_iff] using h⟩
  refine ⟨fun G => G, F2.linearMap (.mk' (fun T x y => T () x (column y)) fun _ _ => rfl), degLE_of_affine .id,
    fun P => ⟨fun _ x => Function.extend column (P x) 0, funext₂ fun x y => column.injective.extend_apply (P x) 0 y⟩,
    fun G T form => ?_⟩
  obtain ⟨secret, E, rank, eq⟩ := form ()
  refine ⟨fun ν x k => secret ν x (k.1, e k.2), _, (rank.submatrix id column).mono ?_, fun _ _ => eq _ _⟩
  refine (le_mul_of_one_le_right (by positivity) one).trans_eq ?_
  simp only [Fintype.card_prod, Index.card, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

section
variable {α J M S R C : Type} {N ρ ρ' : ℕ} [Fintype J] [Fintype M] [Fintype S] [Fintype R] [Fintype C]

theorem degLE_smallFactors [Bits α] (I : Fin N ⊕ Fin ρ' ≃ Fin ρ) {U : α → Fam M S S} (hU : DegLE U 1)
    (Γ : Positioned ρ' (J × (Fin N → M)) S R C) : DegLE (fun x => smallFactors I (U x) Γ) N :=
  degLE_family fun j r c => by
    simp only [smallFactors_apply]
    exact degLE_sum_mul (e := 0) (fun ν => degLE_prod fun t => degLE_entry hU (ν t) _ _) (fun _ => DegLE.const _) le_rfl

theorem thin_smallFactors (I : Fin N ⊕ Fin ρ' ≃ Fin ρ) (U : Fam M S S) {ε : ℝ}
    {F : Positioned ρ' (J × (Fin N → M)) S R C} (h : Thin ε F) : Thin ε (smallFactors I U F) := by
  classical
  have total : ρ = N + ρ' := by simpa using (Fintype.card_congr I).symm
  have sizes (X : Type) [Fintype X] :
      Fintype.card ((Fin ρ' → S) × X) * Fintype.card (Fin N → S) = Fintype.card ((Fin ρ → S) × X) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [total]
    ring
  refine (h.kron_along (fun (j : J) k (x y : Fin N → S) => if k.1 = j then ∏ i, U (k.2 i) (x i) (y i) else 0)
    (fun r : (Fin ρ → S) × R => (fun o => r.1 (I (.inr o)), r.2)) (fun r i => r.1 (I (.inl i)))
    (fun c : (Fin ρ → S) × C => (fun o => c.1 (I (.inr o)), c.2)) (fun c i => c.1 (I (.inl i)))
    (sizes R) (sizes C)).congr fun j r c => ?_
  simp [smallFactors_apply, Fintype.sum_prod_type]

end

/-- If the excess `f` is large, a term `U_I(Γ)` with `f + w + 1` small factors can be replaced by an admissible family.
The predicate `Rest` describes the other terms, which do not change. -/
theorem remove_small_factors (hard : Assumption) (μ₀ w : ℕ) : ∀ᶠ f in atTop, ∀ {d p m ρ ρ' : ℕ} (J : Index d)
    (S : Index (d + w + 5)) (R : Index p) (C : Index m) (I : Fin (f + w + 1) ⊕ Fin ρ' ≃ Fin ρ), d + p = m + f → w + 4 ≤ m →
    ∀ Rest : ∀ n, (Fin n → Positioned ρ (J n) (S n) (R n) (C n)) × Fam (Fin (n ^ μ₀)) (S n) (S n) →
      Positioned ρ (J n) (S n) (R n) (C n) → Prop,
    (CanLookUniform fun n π T => ∃ Γ E, Rest n π E ∧ T = smallFactors I π.2 Γ + E) →
    CanLookUniform fun n π T => ∃ A E, Rest n π E ∧ Admissible ((f + w + 2) * (1 / (n : ℝ) ^ w)) A ∧ T = A + E := by
  obtain ⟨c, poly⟩ := polynomial_family hard
  obtain ⟨μ, pads⟩ := square_pads hard (μ₀ + c * (μ₀ + 1)) w
  filter_upwards [eventually_ge_atTop μ] with f large d p m ρ ρ' J S R C I excess wide Rest h
  obtain ⟨k, bounded, monomials, poly⟩ := poly (f + μ₀ * (f + w + 1)) w (f + w + 1) (by omega)
  have := PolyCard.fin bounded
  -- The degree is so high that the length of the seed does not depend on the excess.
  have short : ∀ᶠ n in atTop, Fintype.card (Fin (n ^ μ₀) × Fin (k n)) ≤ n ^ (μ₀ + c * (μ₀ + 1)) := by
    filter_upwards [monomials] with n monomials
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_left (n := f + w + 1) (by omega)).1
      (monomials.trans_eq ((congrArg (n ^ ·) (by ring)).trans (pow_mul n _ _))))
  -- Step 1: a second polynomial.
  have substituted := h.subst (poly (J.prod (positions (f + w + 1) (.digits μ₀))) ((positions ρ' S).prod R)
      ((positions ρ' S).prod C) (by omega) (by omega))
    (R := fun n π T => ∃ u F E, Thin (1 / (n : ℝ) ^ w) F ∧ Rest n π.1 E ∧ T = smallFactors I π.1.2 (polynomial π.2 u) + F + E)
    (fun _ π => smallFactors I π.2) (fun _ Γ => degLE_smallFactors I (degLE_of_affine IsAffine.id.snd) Γ) (.of_forall (by
      rintro n π _ ⟨Γ, E, rest, rfl⟩
      refine ⟨Γ, E, rfl, ?_⟩
      rintro coeff _ ⟨u, F, thin, rfl⟩
      exact ⟨u, _, E, thin_smallFactors I π.2 thin, rest, by rw [map_add]⟩))
  -- Step 2: the one-time pad.
  have encrypted := substituted.encrypt (pads J S (fun n => Fin (n ^ μ₀) × Fin (k n)) short)
    (R := fun n π T => ∃ u F E P, Thin (1 / (n : ℝ) ^ w) F ∧ Rest n π.1.1 E ∧
      T = smallFactors I π.1.1.2 (polynomial π.1.2 u) + F + E ∧
      Rewritten π.2.1 (1 / (n : ℝ) ^ w * Fintype.card (J n × S n)) P ∧ π.2.2 = P + diagonal π.1.1.2 u)
    (.of_forall fun n π T ⟨u, F, E, thin, rest, eq⟩ =>
      ⟨diagonal π.1.2 u, fun G P pad => ⟨u, F, E, P, thin, rest, eq, pad, rfl⟩⟩)
  -- Steps 3 and 4: add the public evaluation.
  refine encrypted.mask (f + w + 1 + 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n one
  have one : (1 : ℝ) ≤ n := by exact_mod_cast one
  have pos : (0 : ℝ) < n := by linarith
  refine ⟨fun π => π.1.1, fun π => evaluation I π.1.2 π.2.2, .id, (degLE_of_affine IsAffine.id.fst.fst).mono (by omega),
    degLE_evaluation I (degLE_of_affine IsAffine.id.fst.snd) (degLE_of_affine IsAffine.id.snd.snd),
    Function.surjective_id, ?_⟩
  rintro ⟨⟨π, coeff⟩, G, Φ⟩ _ ⟨u, F, E, P, thin, rest, rfl, pad, rfl : Φ = P + diagonal π.2 u⟩
  have tall : (Fintype.card (Fin (n ^ μ)) * Fintype.card (C n) : ℝ) ≤
      1 / (n : ℝ) ^ w * (Fintype.card (S n) * Fintype.card (R n)) := by
    simp only [Fintype.card_fin, Index.card, Nat.cast_pow]
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    simp only [← pow_add]
    exact pow_le_pow_right₀ one (by omega)
  refine ⟨_, E, rest, ((admissible_difference (by positivity) I π.2 coeff u pad tall).add
    (.of_thin (by positivity) thin)).mono (le_of_eq (by push_cast; ring)), ?_⟩
  simp only [LinearMap.id_apply]
  abel

/-- Proposition 13.2, with the digits grouped into positions. -/
theorem shortening_positioned (hard : Assumption) (w : ℕ) : ∀ᶠ f in atTop, ∃ ρ > 0, ∀ d, ∀ᶠ p in atTop,
    ∀ (J : Index d) (S : Index (d + w + 5)) (R : Index p), ∃ (m : ℕ) (C : Index m) (K : ℝ), d + p = m + f ∧
      CanLookUniform fun n (Z : Fin n → Positioned ρ (J n) (S n) (R n) (C n)) T =>
        ∃ ψ E, Admissible (K * (1 / (n : ℝ) ^ w)) E ∧ T = combine Z ψ + E := by
  obtain ⟨μ₀, splits⟩ := split hard
  filter_upwards [remove_small_factors hard μ₀ w] with f remove
  obtain ⟨ρ', splits⟩ := splits f w (f + w + 1)
  refine ⟨f + w + 1 + ρ', by omega, fun d => ?_⟩
  filter_upwards [splits (d + w), eventually_ge_atTop (f + w + 4)] with p splits large J S R
  obtain ⟨m, C, excess, splits⟩ := splits J S R
  -- The terms with `I ∈ done` have been removed.
  have removed (done : Finset (Fin (f + w + 1) ⊕ Fin ρ' ≃ Fin (f + w + 1 + ρ'))) : ∃ K : ℝ, CanLookUniform fun n
      (π : (Fin n → Positioned (f + w + 1 + ρ') (J n) (S n) (R n) (C n)) × Fam (Fin (n ^ μ₀)) (S n) (S n)) T =>
        ∃ (ψ : _) (Γ : _ → _) (E : _), Admissible (K * (1 / (n : ℝ) ^ w)) E ∧
          T = combine π.1 ψ + (∑ I ∈ doneᶜ, smallFactors I π.2 (Γ I) + E) := by
    induction done using Finset.induction_on with
    | empty =>
      refine ⟨1, splits.mono (.of_forall ?_)⟩
      rintro n π _ ⟨ψ, _, ⟨Γ, F, thin, rfl⟩, rfl⟩
      exact ⟨ψ, Γ, F, .of_thin (by positivity) (thin.mono (one_mul _).ge), by rw [Finset.compl_empty]⟩
    | insert I done new ih =>
      obtain ⟨K, ih⟩ := ih
      refine ⟨f + w + 2 + K, (remove J S R C I excess (by omega)
        (fun n π T => ∃ (ψ : _) (Γ : _ → _) (E : _), Admissible (K * (1 / (n : ℝ) ^ w)) E ∧
          T = combine π.1 ψ + (∑ I' ∈ (insert I done)ᶜ, smallFactors I' π.2 (Γ I') + E))
        (ih.mono (.of_forall ?_))).mono (.of_forall ?_)⟩
      · rintro n π _ ⟨ψ, Γ, E, admissible, rfl⟩
        refine ⟨Γ I, _, ⟨ψ, Γ, E, admissible, rfl⟩, ?_⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_compl.2 new), Finset.compl_insert, add_assoc (smallFactors I _ _),
          add_left_comm (combine _ _)]
      · rintro n π _ ⟨A, _, ⟨ψ, Γ, E, admissible, rfl⟩, hA, rfl⟩
        exact ⟨ψ, Γ, A + E, (hA.add admissible).mono (add_mul ..).ge, by abel⟩
  obtain ⟨K, h⟩ := removed Finset.univ
  refine ⟨m, C, K, excess, h.map 1 (.of_forall fun n =>
    ⟨fun π => π.1, .id, degLE_of_affine IsAffine.id.fst, Function.surjective_id, ?_⟩)⟩
  rintro π _ ⟨ψ, Γ, E, admissible, rfl⟩
  exact ⟨ψ, E, admissible, by rw [Finset.compl_univ, Finset.sum_empty, zero_add E, LinearMap.id_apply]⟩

end Shortening

open Shortening in
/-- **Proposition 13.2.** If the excess `f` is large, a combination of `n` public families plus an admissible family can
look uniform. -/
theorem shortening (hard : Assumption) (w : ℕ) : ∀ᶠ f in atTop, ∀ d, ∃ x ≥ w, ∀ᶠ p in atTop, ∀ m, d + x + p = m + f →
    ∀ (J : Index d) (X : Index x) (R : Index p) (C : Index m),
      CanLookUniform fun n (Z : Fin n → Fam (J n) (X n × R n) (C n)) (T : Fam (J n) (X n × R n) (C n)) =>
        ∃ ψ E, Admissible (1 / (n : ℝ) ^ w) E ∧ T = combine Z ψ + E := by
  filter_upwards [shortening_positioned hard (w + 1)] with f ⟨ρ, pos, h⟩ d
  let S := Index.digits (d + (w + 1) + 5)
  refine ⟨(d + (w + 1) + 5) * ρ, le_trans (by omega) (Nat.le_mul_of_pos_right _ pos), ?_⟩
  filter_upwards [h d] with p h m excess J X R C
  obtain ⟨m', C', K, excess', h⟩ := h J S R
  refine h.map 1 ?_
  filter_upwards [eventually_const_div_le K w] with n absorb
  let x := X.equiv (positions ρ S) rfl n
  let c := C.equiv ((positions ρ S).prod C') (by omega) n
  let Λ : Positioned ρ (J n) (S n) (R n) (C' n) →ₗ[F2] Fam (J n) (X n × R n) (C n) := restrict id (Prod.map x id) c
  refine ⟨fun Z i => Λ (Z i), Λ, degLE_pi.2 fun i => (degLE_of_affine (.apply i)).linearMap Λ,
    restrict_surjective Function.injective_id (x.prodCongr (Equiv.refl _)).injective c.injective, ?_⟩
  rintro Z _ ⟨ψ, E, admissible, rfl⟩
  rw [mul_one_div] at admissible
  exact ⟨ψ, Λ E, (admissible.mono absorb).restrict x c (Fintype.card_congr x.symm) (Fintype.card_congr c.symm),
    by simp only [combine, map_add, map_sum, map_smul]⟩

end BeyondAlekhnovich
