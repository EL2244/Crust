import MaxCutOneWay.Background.Broken
import MaxCutOneWay.Function.Drawing
import MaxCutOneWay.Reduction.Yao
import MaxCutOneWay.Reduction.ZeroWeight

/-!
# An attacker finds cliques of weight zero (Lemmas 9.1 and 9.2)

This is the whole reduction, for any parameters of Construction 8.2 and in any model of computation. Both theorems of
the paper come from it, by choosing the parameters.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter Parameters

-- Instance search finds the sizes of long tuples of tables.
set_option synthInstance.maxSize 4096

/-- **Lemma 9.1 at one length.** If the attacker inverts `f` with probability `1 / A ≥ 2 (7/8) ^ λ`, then `2 λ A` calls
to it invert Φ with constant probability. -/
theorem Parameters.amplification (P : Parameters) [P.Valid]
    (attacker : (Fin P.copies → P.Puzzle) → Law (Fin P.copies → P.Seed)) (A : ℕ) [NeZero (P.copies * (2 * A))]
    (succeeds : 1 / (A : ℝ) ≤ inversion P.f attacker) (rare : (7 / 8 : ℝ) ^ P.copies ≤ (2 * A : ℝ)⁻¹) :
    1 / 20 ≤ recovery Φ (amplified Φ P.draw attacker (P.copies * (2 * A))) := by
  have values : 100 * (P.b : ℝ) ^ P.k ≤ (P.q : ℝ) ^ (P.κ + 1) := by
    exact_mod_cast P.le_pow_κ.trans (Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _))
  refine le_recovery_amplified (almostInjective_Φ (by rw [ZMod.card]; linarith)) P.draws (le_trans ?_ succeeds)
  push_cast
  rw [div_mul_cancel_left₀ (Nat.cast_ne_zero.2 (NeZero.ne _))]
  exact (add_le_add rare le_rfl).trans_eq (by ring)

variable [Scale] [Model] {P : ℕ → Parameters} [Tame P] [valid : ∀ N, (P N).Valid] {good : Filter ℕ}
  {δ α β ρ θ y e x : ℝ}

/-- **Lemma 9.1.** An attacker on `f` gives an inverter for Φ, whose cost is the attacker's cost divided by its
success. -/
theorem Broken.hasInverter (broken : Broken (fun N => (P N).f) good e x) (large : good ≤ atTop)
    (sizes : Exponents P δ α β ρ θ y) (tables : 2 * δ ≤ e) (copies : x < y) :
    HasInverter (fun N => (P N).k) (fun N => (P N).b) (fun N => (P N).q) (fun N => (P N).D - 1) (fun N => (P N).κ + 1)
      good (x + e) := by
  obtain ⟨attacker, cost, A, _, grows, pos, succeeds⟩ := broken
  have := sizes.vertices
  have := sizes.vertices.nonneg
  have := grows_values P sizes.secrets
  have := grows.nonneg
  have _ (N) : NeZero ((P N).copies * (2 * A N)) := ⟨(Nat.mul_pos (NeZero.pos _) (Nat.mul_pos two_pos (pos N))).ne'⟩
  have seeds : Drawable (fun N => (P N).Seed) e := ⟨.unif⟩
  have indices : Sized (fun N => (P N).Tables (ZMod (P N).q)) e := .infer
  have secrets : Sized (fun N => Clique (P N).k (P N).b) 0 := .infer
  have values : Sized (fun N => Fin ((P N).κ + 1) → ZMod (P N).q) 0 := .infer
  have twice : Grows (fun N => 2 * A N) x := .infer
  have attempts : Grows (fun N => (P N).copies * (2 * A N)) x := .infer
  refine ⟨_, samples_amplified seeds indices secrets values local_Φ (local_draw P) cost _ (attempts := attempts), ?_⟩
  filter_upwards [succeeds, sizes.copies.filter_mono large, (twice.le y copies).filter_mono large]
    with N succeeds many bound
  refine (P N).amplification (attacker N) (A N) succeeds (many.trans ?_)
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  exact inv_anti₀ (mul_pos two_pos (Nat.cast_pos.2 (pos N))) (by exact_mod_cast bound)

/-- **Lemmas 9.1 and 9.2 together.** For weights up to `n ^ ξ`, the cost is the number `n ^ (θ ξ)` of guesses of the
carries, times the cost `n ^ t` of counting and listing. Matrices are multiplied with the exponent `w`. -/
theorem Broken.zeroWeightClique (broken : Broken (fun N => (P N).f) good e x) (large : good ≤ atTop)
    (sizes : Exponents P δ α β ρ θ y) (tables : 2 * δ ≤ e) (copies : x < y) {w t ξ : ℝ} (two : 2 ≤ w) (above : ω < w)
    (counting : 2 * β + w * α ≤ t) (listing : 3 * α + ρ + x + e ≤ t)
    (n W : ℕ → ℕ) (size : ∀ N, (P N).a * (P N).b = n N) [Param W] [Grows W ξ] :
    Computes good (θ * ξ + t) fun N (graph : Weights (P N).k (n N) (W N)) =>
      decide (∃ v, cliqueWeight graph v = 0) := by
  have : 0 ≤ x := broken.nonneg
  have : 0 ≤ ρ := (sizes.retries 0).nonneg
  have : 0 ≤ α := sizes.pieces.nonneg
  -- The attacker solves one random puzzle with constant probability,
  have inverter := broken.hasInverter large sizes tables copies
  -- so with masks and retries it lists the false positives of any piece,
  have lists := inverter.hasListing (vertices := sizes.vertices) (tables := by linarith) sizes.retries
  -- so comparing its lists with the count shows whether some clique has the zero vector as its weight,
  have vectors := lists.decidesVectors (a := fun N => (P N).a) (h := fun N => (P N).k / 3) (e := t)
    (parts := fun N => (Nat.mul_div_cancel' (valid N).thirds).symm)
    (long := fun N => (P N).vector_length.symm ▸ (P N).le_pow_d)
    sizes.vertices sizes.pieces sizes.secrets (grows_values P sizes.secrets) two above
    (tables := by linarith) (counting := counting) (listing := by linarith)
  -- and integers become vectors when we guess the carries.
  exact vectors.integers (fun N => (P N).B) n W (sizes.part.of_le fun N => (size N).ge) size (input := by linarith)
    (fun N => (valid N).three_le) (fun N => (valid N).base) (fun N => (P N).le_q) sizes.carries

end MaxCutOneWay
