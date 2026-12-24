import EvaluationWithoutOT.Sanity.Privacy
import EvaluationWithoutOT.Sanity.Advantages
import EvaluationWithoutOT.OneOracle

/-!
# OT and key agreement exist relative to some oracle

The separations would be empty if our definitions of OT and key agreement could never be met. Here they are met, in both
models, by an oracle of the same shape as the paper's two, which is fixed in the same way.
-/

noncomputable section
namespace EvaluationWithoutOT
open Filter Shared Sanity

private theorem superpolynomial_two_pow : Superpolynomial (2 ^ ·) := fun c =>
  (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) c one_lt_two).eventuallyLE.mono fun κ h =>
    (Nat.cast_le (α := ℝ)).1 (by simpa using h)

private theorem twice_inv_pow_le {κ : ℕ} (large : 2 ≤ κ) (c : ℕ) : 2 * (1 / (κ : ℝ) ^ (c + 1)) ≤ 1 / (κ : ℝ) ^ c := calc
  _ ≤ κ * (1 / (κ : ℝ) ^ (c + 1)) := by gcongr; exact_mod_cast large
  _ = _ := by field

/-- An eavesdropper can be run on the messages in a view. -/
private theorem onViews {m : Model} {O : Oracle} {eve : ℕ → Law (List BitString → Bool)}
    (h : EfficientAdversary m O eve) : EfficientAdversary m O fun κ => (eve κ).map fun e (v : View) => e v.messages :=
  let ⟨n, _, efficient, coins⟩ := h
  ⟨n, _, efficient.comp (φ := fun x : BitString × View => (x.1, x.2.messages)) (by polytime),
    fun κ => by simp only [coins, Law.map_map]⟩

theorem ot_relative_to_some_oracle : OTRelativeToSomeOracle := by
  obtain ⟨ω, O, typical, realizes, -⟩ := exists_oracle polySize (fun _ : Unit => runs)
    fun j : {j : Party × Inputs × Inputs // Alike j.1 j.2.1 j.2.2} => hard j.2
  have secure {m : Model} {D : ℕ → Law (View → Bool)} (hD : EfficientAdversary m O D) (c : ℕ) :
      ∀ᶠ κ : ℕ in atTop, Private (real ω κ) (D κ) (1 / (κ : ℝ) ^ c) := by
    have gaps := WithSecurity.all (fun j => (realizes.secure j).gap) fun _ _ _ _ _ le h => h.trans le
    filter_upwards [gaps.efficient superpolynomial_two_pow (fun _ _ _ _ le h j => (h j).trans le) hD c]
      with κ small p i i' alike
    exact (Law.ex_sub ..).ge.trans (small ⟨(p, i, i'), alike⟩)
  refine ⟨O, fun m => ?_⟩
  have efficient := (realizes.efficient ()).of_uniform m
  refine ⟨⟨real ω, efficient, fun A B hA hB c => Eventually.frequently ?_⟩,
    real ω, efficient, fun eve hE c => Eventually.frequently ?_⟩
  · filter_upwards [secure hA c, secure hB c] with κ privateA privateB
    exact transferFailure_le typical privateA privateB
  · filter_upwards [secure (onViews hE) (c + 1), eventually_ge_atTop 2] with κ privateE large
    exact (agreementFailure_le typical privateE).trans (twice_inv_pow_le large c)

end EvaluationWithoutOT
