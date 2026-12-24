import BeyondAlekhnovich.Rewriting.Rule
import BeyondAlekhnovich.Shortening.Seed

/-!
# A family as a polynomial in a short seed (Lemma 13.4)
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- The rewriting rule for a stacked matrix, with no tiles. The secret has `n ^ O(f + w + 1)` bits, where `f` is the
excess. -/
theorem long_secret (hard : Assumption) : ∃ c : ℕ, ∀ (f w : ℕ) {d p m : ℕ} (J : Index d) (R : Index p) (C : Index m),
    d + p ≤ m + f → w + 4 ≤ m →
    CanLookUniform fun n (G : Fin (n ^ (c * (f + w + 4 + 1))) → Fam (J n) (R n) (C n)) (T : Fam (J n) (R n) (C n)) =>
      ∃ s F, Thin (1 / (n : ℝ) ^ w) F ∧ T = combine G s + F := by
  obtain ⟨c, rule⟩ := rewriting hard
  refine ⟨c, fun f w d p m J R C excess large => ?_⟩
  obtain ⟨h, rfl⟩ : ∃ h, m = h + 4 + w := ⟨m - 4 - w, by omega⟩
  let one : Index 0 := ⟨fun _ => Unit, fun _ => by simp⟩
  refine (rule (f + w + 4) h 0 C (J.prod R) one one (fun _ => Unit) (by omega) (by omega)).map 1 ?_
  filter_upwards [eventually_gt_atTop 0] with n pos
  refine ⟨fun (G : Fam _ (C n) (J n × R n)) ν j r c => G ν c (j, r),
    F2.linearMap (.mk' (fun T j r c => T () (c, ()) ((j, r), ())) fun _ _ => rfl),
    degLE_of_affine (X := Fam _ (C n) (J n × R n)) (by fun_prop), fun T => ⟨fun _ c x => T x.1.1 x.1.2 c.1, rfl⟩,
      fun G T form => ?_⟩
  obtain ⟨S, E, low, hT⟩ := form ()
  refine ⟨fun ν => S ν () (), fun j r c => E (c, ()) ((j, r), ()), .of_rows (by positivity)
    ((low.submatrix (fun c : C n => (c, ())) fun x : J n × R n => (x, ())).mono ?_), funext₃ fun j r c => (hT _ _).trans ?_⟩
  · rw [C.card, Nat.cast_pow, pow_add _ (h + 4) w, one_div_mul_eq_div, mul_div_cancel_right₀ _ (by positivity)]
  · simp only [combine, Pi.add_apply, Finset.sum_apply]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm ..)

/-- **Lemma 13.4.** Up to thin noise, a family of excess at most `f` can be a public polynomial of any degree `N` in a
hidden seed. The number `k ^ N` of monomials does not grow with `N`, so a higher degree means a shorter seed. -/
theorem polynomial_family (hard : Assumption) : ∃ c : ℕ, ∀ f w N : ℕ, 0 < N → ∃ k : ℕ → ℕ, PolyBounded k ∧
    (∀ᶠ n in atTop, k n ^ N ≤ n ^ (c * (f + w + 1))) ∧
    ∀ {d p m : ℕ} (J : Index d) (R : Index p) (C : Index m), d + p ≤ m + f → w + 4 ≤ m →
      CanLookUniform fun n (coeff : (Fin N → Fin (k n)) → Fam (J n) (R n) (C n)) (T : Fam (J n) (R n) (C n)) =>
        ∃ u F, Thin (1 / (n : ℝ) ^ w) F ∧ T = polynomial coeff u + F := by
  obtain ⟨c₁, secret⟩ := long_secret hard
  obtain ⟨c₂, seed⟩ := short_seed hard
  refine ⟨c₂ * (5 * c₁ + 1), fun f w N pos => ?_⟩
  obtain ⟨k, bounded, monomials, seed⟩ := seed (c₁ * (f + w + 4 + 1)) N pos
  refine ⟨k, bounded, ?_, fun J R C excess large => ?_⟩
  · filter_upwards [monomials, eventually_gt_atTop 0] with n h hn
    rw [mul_assoc]
    exact h.trans (Nat.pow_le_pow_right hn
      (Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (c₁ * (f + w)), Nat.zero_le (f + w)])))
  have := PolyCard.fin bounded
  have substituted := (secret f w J R C excess large).subst seed (d := 1)
    (R := fun n π T => ∃ u F, Thin (1 / (n : ℝ) ^ w) F ∧ T = combine π.1 (polynomial π.2 u) + F)
    (fun _ => Fintype.linearCombination F2)
    (fun n s => degLE_of_affine (f := (combine · s)) (.sum Finset.univ fun i => .const_smul (s i) (.apply i)))
    (.of_forall fun n G T ⟨s, F, thin, h⟩ => ⟨s, F, h, fun M s' ⟨u, h'⟩ => ⟨u, F, thin, congrArg (combine G · + F) h'⟩⟩)
  refine substituted.map 2 (.of_forall fun n => ⟨fun π v => combine π.1 (π.2 v), .id, ?_, Function.surjective_id, ?_⟩)
  · exact degLE_pi.2 fun v => .sum _ fun i _ =>
      DegLE.smul (d := 1) (e := 1) (degLE_of_affine (by fun_prop)) (degLE_of_affine (by fun_prop))
  · rintro π T ⟨u, F, thin, rfl⟩
    exact ⟨u, F, thin, by simp only [LinearMap.id_apply, ← linearCombination_eq_combine, polynomial, map_sum, map_smul]⟩

end BeyondAlekhnovich
