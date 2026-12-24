import OilAndVinegar.Corollary.Circuits
import OilAndVinegar.Corollary.Uniqueness
import Shared.LinearAlgebra.GrowthTactic

/-!
# From one-wayness to the hypothesis of Theorem 1.1 (Section 8)

If preimages are hard to find, then so is the oil space, because it inverts the public map (`Corollary/Inversion`).
Then so is any subspace of its dimension on which the polar forms vanish, because there is almost never another one
(`Corollary/Uniqueness`). And the polar forms have the distribution that Theorem 1.1 is about (`Corollary/PolarForms`).
-/

noncomputable section
namespace OilAndVinegar
open Complexity Corollary Cryptography Filter Shared
open Fintype (card)

variable {F : Type} [Field F] [Fintype F] [Bits F] {r p g c : ℝ}

/-! ## The sizes of a signature key -/

namespace Corollary

theorem two_mul_oilDimension_le (hr : 2 ≤ r) (n : ℕ) : 2 * oilDimension r n ≤ n := by
  have half : (oilDimension r n : ℝ) ≤ n / 2 :=
    (Nat.floor_le (div_nonneg n.cast_nonneg (by linarith))).trans (div_le_div_of_nonneg_left n.cast_nonneg two_pos hr)
  exact_mod_cast (le_div_iff₀' two_pos).1 half

/-- A large key has enough forms to rule out rivals. -/
theorem eventually_enough_forms (hr : 0 < r) : ∀ᶠ n in atTop, 12 * n ≤ oilDimension r n * (oilDimension r n - 1) := by
  growth

/-- The failure rate that Theorem 1.1 asks for, and the chance of a rival, tend to 0. -/
theorem eventually_errors_lt {q δ : ℝ} (hr : 0 < r) (hc : 0 < c) (hq : 1 < q) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, q ^ (-(n : ℝ) ^ (1 + c)) + oilDimension r n / q ^ n < δ := by
  growth

end Corollary

/-- Signature keys, with `K = o`, are in the range of Theorem 1.1 for every `g < 1`. -/
theorem inRange_signature (hr : 2 < r) (hg : g < 1) (hc : 0 < c) : InRange g c (fun _ => r) (oilDimension r) := by
  have positive : 0 < r := by linarith
  have small_ratio : ∀ᶠ n : ℕ in atTop, r ≤ (n : ℝ) ^ c := by growth
  have many_forms : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ g ≤ oilDimension r n := by growth
  exact ⟨PolyBounded.id.mono (oilDimension_le (by linarith)), (small_ratio.and many_forms).mono fun _ h => ⟨hr, h⟩⟩

/-! ## The two implications -/

theorem Corollary.oilSpaceIsHidden_iff : OilSpaceIsHidden F r p ↔ ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ finder : PublicKey F (oilDimension r n) n → Fin (oilDimension r n) → Fin n → F,
      HasCirc finder (n ^ C) → findRate finder ≤ p := .rfl

variable [Faithful F]

/-- **If signatures are hard to forge, then the oil space is hard to find.** Suppose that a finder succeeds on more than
7/8 of the keys. Then on more than 1/16 of the keys it succeeds and the coset is good, and there it inverts the map. -/
theorem SignaturesAreHardToForge.oilSpaceIsHidden {hash} (h : SignaturesAreHardToForge F r hash) (hr : 2 < r) :
    OilSpaceIsHidden F r (7 / 8) := by
  refine oilSpaceIsHidden_iff.2 fun C => ?_
  obtain ⟨C', small⟩ := inverter_is_small (F := F) (oilDimension_le (r := r) (by linarith)) C
  filter_upwards [h (C' + 1), small, eventually_ge_atTop 16] with n one_way small large finder circuit
  have half := two_mul_oilDimension_le hr.le n
  obtain ⟨x, inverts⟩ := finder_inverts (by omega) finder (hash n)
  have rarely : findRate finder - 13 / 16 ≤ 1 / 16 := calc
    _ ≤ (1 / (n ^ (C' + 1) : ℕ) : ℝ) := inverts.trans <|
      one_way (inverter x finder) ((small x finder circuit).mono (Nat.pow_le_pow_right (by omega) C'.le_succ))
    _ ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large.trans (Nat.le_self_pow C'.succ_ne_zero n))
  linarith only [rarely]

/-- **If the public map is one-way, then the oil space is hard to find.** The targets are images of uniform points. -/
theorem PublicMapIsOneWay.oilSpaceIsHidden (h : PublicMapIsOneWay F r) (hr : 2 < r) : OilSpaceIsHidden F r (7 / 8) :=
  SignaturesAreHardToForge.oilSpaceIsHidden (hash := fun _ P => law (publicMap P)) h hr

/-- **If the oil space is hard to find, then so is any solution for the polar forms.** A solver fails with
probability almost `1 - p`, which is far more than the hypothesis of Theorem 1.1 asks for. -/
theorem OilSpaceIsHidden.searchSometimesFails (h : OilSpaceIsHidden F r p) (hr : 2 < r) (hp : p < 1) (hc : 0 < c) :
    SearchSometimesFails F (polarType F) c (fun _ => r) (oilDimension r) := by
  intro C
  have positive : 0 < r := by linarith
  have le := oilDimension_le (r := r) (by linarith)
  obtain ⟨C', small⟩ := finder_is_small (F := F) le C
  filter_upwards [oilSpaceIsHidden_iff.1 h C', small, eventually_enough_forms positive,
    eventually_errors_lt positive hc (one_lt_card (F := F)) (sub_pos.2 hp)] with n hidden small enough errors
  intro solver circuit
  have rarely := hidden (fun P => solver (polarForms P)) (small solver circuit)
  calc
    _ < 1 - (p + oilDimension r n / (card F : ℝ) ^ n) := by linarith only [errors]
    _ ≤ _ := sub_le_comm.1 ((solver_finds_oilSpace (le n) enough solver).trans (add_le_add rarely le_rfl))

end OilAndVinegar
