import Superquadratic.Tautologies
import Superquadratic.PolynomialTime
import Superquadratic.Balancing
import Superquadratic.FewNonlocalLines
import Superquadratic.ManyNonlocalLines
/-!
# The lower bound

The tautology says that a small linked data structure cannot exist. Once the lines of a proof are balanced
(`balance_proof`), call a line nonlocal if it notices two distant parts of that structure, when the structure is hidden
among N random decoys. The bound is the product of two estimates for the expected number of such lines:

* `many_nonlocal_lines`: there are at least about m^(1/8), or else distant parts could be shown different tables;
* `few_nonlocal_lines`: there is at most about one for every N² symbols, by Khrapchenko's argument.
-/
namespace Superquadratic
open ProofSystems.Frege Filter
attribute [local irreducible] tseitin

/-- **Proposition 8.3.** Every balanced refutation has size more than N² m^(1/8) u⁻⁹. -/
theorem refutations_are_large : for_large_b ∀ π : Refutation, N ^ 2 * u ^ (κ / 8 - 9) < π.size := by
  filter_upwards [many_nonlocal_lines, few_nonlocal_lines, large_κ, constant_le_r fun _ => 2] with _ many few hκ two π
  by_contra! short
  have moderate : π.length < N ^ 3 :=
    calc π.length ≤ N ^ 2 * u ^ (κ / 8 - 9) := π.length_le_size.trans short
      _ < N ^ 2 * N := Nat.mul_lt_mul_of_pos_left
          (N_eq ▸ Nat.pow_lt_pow_right (two.trans r_le_u) (by omega)) (Nat.pow_pos N_pos)
  have r_pos : (0 : ℝ) < r := mod_cast r_pos
  have N_pos : (0 : ℝ) < N := mod_cast N_pos
  apply lt_irrefl ((q : ℝ) / r)
  calc (q : ℝ) / r < meanNonlocal π := many π moderate
    _ ≤ (u : ℝ) ^ 4 * r * π.size / (N : ℝ) ^ 2 := few π
    _ ≤ (u : ℝ) ^ 4 * r * (N ^ 2 * u ^ (κ / 8 - 9) : ℕ) / (N : ℝ) ^ 2 := by gcongr
    _ = (q : ℝ) / r := by
        rw [q, show κ / 8 - 4 = κ / 8 - 9 + 5 by omega, pow_add u _ 5]
        generalize u ^ (κ / 8 - 9) = n
        push_cast [u_eq]
        field_simp

theorem eighth_root_eq [Parameters] (hκ : 88 ≤ κ ∧ 8 ∣ κ) :
    (m : ℝ) ^ (1 / 8 : ℝ) = (u : ℝ) ^ (κ / 8 - 10) * (u : ℝ) ^ 10 := by
  rw [← pow_add, m_eq, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
  have : (κ : ℝ) = 8 * (κ / 8 - 10 + 10 : ℕ) := mod_cast (by omega)
  congr 1
  linarith

/-- A short proof of a formula that denies the constraints would give a small balanced refutation. -/
theorem proofs_are_large (F : System) : for_large_b ∀ A lines, Denies A constraints r → A.size ≤ N * r →
    F.Proof A lines → (N : ℝ) ^ 2 * (m : ℝ) ^ (1 / 8 : ℝ) / (u : ℝ) ^ 10 < proofSize lines := by
  filter_upwards [balance_proof F, refutations_are_large, large_κ] with _ balance large hκ A lines denies small proof
  suffices N ^ 2 * u ^ (κ / 8 - 10) < proofSize lines by
    rw [eighth_root_eq hκ, ← mul_assoc, mul_div_cancel_right₀ _ (mod_cast (Nat.pow_pos u_pos).ne')]
    exact mod_cast this
  by_contra! short
  obtain ⟨π, size⟩ := balance A lines _ denies small proof short
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right u_pos (by omega)))
  refine (large π).not_ge (size.trans_eq ?_)
  rw [show κ / 8 - 9 = κ / 8 - 10 + 1 by omega]
  ring

theorem exact_bound_for_any_encoding : ExactBoundForAnyEncoding := fun κ ge dvd F =>
  eventually_large.1 (proofs_are_large F) κ ge dvd

/-- **Theorem 7.3.** The formula τ is small and denies the constraints, however its terms are arranged. -/
theorem exact_bound : ExactBound := by
  intro κ₀ ge dvd F
  suffices for_large_b NeedsMoreThan F τ ((N : ℝ) ^ 2 * (m : ℝ) ^ (1 / 8 : ℝ) / (u : ℝ) ^ 10) from
    eventually_large.1 this κ₀ ge dvd
  filter_upwards [proofs_are_large F, denies_τ, size_τ_le_N_mul_r] with _ large denies small A lines perm
  exact large A lines (denies.of_perm perm) ((size_eq_of_perm perm).trans_le small)

/-! ## From N to n -/

/-- The value of b in τₙ. -/
def bFor (κ n : ℕ) : ℕ := max 1 (Nat.log 2 n / (14 * κ + 1))

theorem tendsto_bFor (κ : ℕ) : Tendsto (bFor κ) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨2 ^ (b * (14 * κ + 1)), fun _ big =>
    le_max_of_le_right ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 (Nat.le_log_of_pow_le one_lt_two big))⟩

/-- For large n, it is the largest b with N r ≤ n. -/
theorem bFor_spec (κ : ℕ) :
    ∀ᶠ n in atTop, 2 ^ ((14 * κ + 1) * bFor κ n) ≤ n ∧ n < 2 ^ ((14 * κ + 1) * (bFor κ n + 1)) := by
  filter_upwards [(tendsto_bFor κ).eventually (eventually_ge_atTop 2), eventually_ge_atTop 1] with n big pos
  rw [show bFor κ n = Nat.log 2 n / (14 * κ + 1) by unfold bFor at *; omega]
  exact ⟨Nat.pow_le_of_le_log (by omega) (Nat.mul_div_le _ _),
    Nat.lt_pow_of_log_lt one_lt_two (Nat.lt_mul_div_succ _ (Nat.succ_pos _))⟩

theorem N_mul_r_eq [Parameters] : N * r = 2 ^ ((14 * κ + 1) * b) := by
  rw [N_eq_two_pow, r, μ, ← pow_add]; congr 1; ring

/-- The bound of Theorem 7.3 as a power of two. -/
theorem bound_eq [Parameters] :
    (N : ℝ) ^ 2 * (m : ℝ) ^ (1 / 8 : ℝ) / (u : ℝ) ^ 10 = 2 ^ (((28 + 1 / 4) * κ - 20 : ℝ) * b) := by
  simp only [N, m, u, r, μ, Nat.cast_pow, Nat.cast_ofNat]
  simp only [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  rw [← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
  congr 1; push_cast; ring

/-- The tautologies with a given κ reach every exponent c with c (1 + 1/(14κ)) < 2 + 1/56 − 10/(7κ). -/
theorem hard_family {κ : ℕ} {c : ℝ} (ge : 88 ≤ κ) (dvd : 8 ∣ κ) (nonneg : 0 ≤ c)
    (hc : c * (14 * κ + 1) < (28 + 1 / 4) * κ - 20) : Hard c (family κ) where
  is3DNF n := @is3DNF_τ ⟨κ, bFor κ n⟩
  tautology n := @tautology_τ ⟨κ, bFor κ n⟩
  explicit := polyTime_family κ
  shallow n := @nesting_τ_le ⟨κ, bFor κ n⟩
  small := by
    filter_upwards [(tendsto_bFor κ).eventually (eventually_large.1 size_τ_le_N_mul_r κ ge dvd), bFor_spec κ] with n h spec
    exact h.trans ((@N_mul_r_eq ⟨κ, bFor κ n⟩).trans_le spec.1)
  long_proofs F := by
    have room : ∀ᶠ b : ℕ in atTop, (14 * κ + 1) * (b + 1) * c ≤ ((28 + 1 / 4) * κ - 20 : ℝ) * b := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (c * (14 * κ + 1) / ((28 + 1 / 4) * κ - 20 - c * (14 * κ + 1))))] with b big
      linarith [(div_le_iff₀ (sub_pos.2 hc)).1 big]
    filter_upwards [(tendsto_bFor κ).eventually ((exact_bound κ ge dvd F).and room), bFor_spec κ]
      with n ⟨bound, room⟩ spec A lines perm proof
    refine lt_of_le_of_lt ?_ (bound A lines perm proof)
    calc (n : ℝ) ^ c ≤ ((2 : ℝ) ^ ((14 * κ + 1) * (bFor κ n + 1))) ^ c :=
          Real.rpow_le_rpow n.cast_nonneg (mod_cast spec.2.le) nonneg
      _ = 2 ^ ((14 * κ + 1) * (bFor κ n + 1) * c) := by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; push_cast; rfl
      _ ≤ 2 ^ (((28 + 1 / 4) * κ - 20 : ℝ) * bFor κ n) := Real.rpow_le_rpow_of_exponent_le one_le_two room
      _ = _ := (@bound_eq ⟨κ, bFor κ n⟩).symm

theorem Hard.mono {c c' : ℝ} {A : ℕ → Formula ℕ} (h : Hard c' A) (le : c ≤ c') : Hard c A :=
  { h with
    long_proofs F := by
      filter_upwards [h.long_proofs F, eventually_ge_atTop 1] with n long pos A' lines perm proof
      exact (Real.rpow_le_rpow_of_exponent_le (mod_cast pos) le).trans_lt (long A' lines perm proof) }

theorem explicit_exponent : ExplicitExponent := hard_family (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem family_is_hard : FamilyIsHard := by
  intro c hc
  obtain ⟨c', le, nonneg, hc'⟩ : ∃ c', c ≤ c' ∧ 0 ≤ c' ∧ c' < 2 + 1 / 56 :=
    ⟨max c 0, le_max_left _ _, le_max_right _ _, max_lt hc (by norm_num)⟩
  filter_upwards [eventually_ge_atTop 88,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / (2 + 1 / 56 - c')))] with κ ge big dvd
  refine (hard_family ge dvd nonneg ?_).mono le
  linarith [(div_le_iff₀ (sub_pos.2 hc')).1 big]

/-- **Theorem 1.1.** -/
theorem superquadratic_bound : SuperquadraticBound := fun c hc =>
  have ⟨κ, hard⟩ := eventually_atTop.1 (family_is_hard c hc)
  ⟨family (8 * κ), hard _ (by omega) (Dvd.intro _ rfl)⟩

end Superquadratic
