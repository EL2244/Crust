import DecodingToLWE.Gaussians.Convolution
import DecodingToLWE.Samples.Laws

/-! # Switching the modulus of one sample (Section 11.4)

Scale every entry of a sample by q / Q and round it at random. The analysis runs the rounding backwards: the new vector is
uniform, and the old one is a randomized rounding of it. If the secret has `w` ones, the old right-hand side is then a sum of
`w` such roundings and a Gaussian error, which is again a rounding. Rounding that once more gives the new inner product plus a
Gaussian error.

All widths are the same fraction `t` of their modulus. -/

noncomputable section
namespace DecodingToLWE
open Matrix Real
variable {Q q n : ℕ} [NeZero Q] [NeZero q] {T t : ℝ}

/-- Scale a residue to the modulus `q` and round it at random. -/
def switch (q : ℕ) (t : ℝ) (x : ZMod Q) : Law (ZMod q) := roundMod q (q * t) (q / Q * x.val)

/-- Switch all entries of a sample independently. -/
def switchSample (q : ℕ) (t : ℝ) (s : Sample Q n (ZMod Q)) : Law (Sample q n (ZMod q)) :=
  (Law.pi fun j => switch q t (s.1 j)).prod (switch q t s.2)

omit [NeZero q] in
private theorem mass_joint (κ : ZMod Q → Law (ZMod q)) (x : ZMod Q) (y : ZMod q) :
    Q * ((unif (ZMod Q)).bind fun x => (κ x).map (x, ·)).mass (x, y) = (κ x).mass y := by
  rw [Law.mass_bind, ex_unif, ZMod.card, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne Q)),
    Finset.sum_eq_single x (fun z _ ne => ?_) (by simp)]
  · exact (κ x).mass_map_of_injective (Prod.mk_right_injective x) y
  · exact (κ z).pr_eq_zero (E := fun y' => (z, y') = (x, y)) fun _ h => ne (Prod.mk.inj h).1

/-- **Lemma 11.3 (e).** A uniform residue and its rounding have nearly the same joint law in both directions. -/
theorem close_switch_reverse (hT : 1 ≤ T) (wide : T ≤ q * t) (wide' : T ≤ Q * t) :
    Close (2 * exp (-T ^ 2)) ((unif (ZMod Q)).bind fun x => (switch q t x).map (x, ·))
      (((unif (ZMod q)).bind fun y => (switch Q t y).map (y, ·)).map Prod.swap) := by
  have q0 : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have Q0 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have t0 : 0 < t := by nlinarith
  refine close_of_proportional (A := theta (q * t) 0 * Q) (B := theta (Q * t) 0 * q) (exp_neg_sq_le_one T)
    (mul_pos (theta_pos (by linarith) _) Q0) fun ⟨x, y⟩ => ?_
  have symmetric : theta (q * t) (q / Q * x.val) * (switch q t x).mass y =
      theta (Q * t) (Q / q * y.val) * (switch Q t y).mass x := by
    rw [switch, switch, theta_mul_mass_roundMod (by linarith), theta_mul_mass_roundMod (by linarith),
      ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => congrArg exp ?_
    simp only [Equiv.neg_apply, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    field_simp
    ring
  rw [mul_assoc, mul_assoc, mass_joint, show (x, y) = (y, x).swap from rfl, Law.mass_map_of_injective _ Prod.swap_injective,
    mass_joint]
  exact ⟨_, theta_mul_justBelow hT wide (q / Q * x.val) (Law.mass_nonneg _ _),
    symmetric ▸ theta_mul_justBelow hT wide' _ (Law.mass_nonneg _ _)⟩

/-- So the new vector may be drawn first. -/
theorem close_switchSample (hT : 1 ≤ T) (wide : T ≤ q * t) (wide' : T ≤ Q * t) (label : (Fin n → ZMod Q) → Law (ZMod Q)) :
    Close (n * (2 * exp (-T ^ 2))) ((labelled label).bind (switchSample q t))
      (labelled fun new => ((Law.pi fun j => switch Q t (new j)).bind label).bind (switch q t)) := by
  have h := ((close_switch_reverse hT wide wide').iid (Fin n)).bind_left fun v =>
    ((label fun j => (v j).1).bind (switch q t)).map (fun j => (v j).2, ·)
  simp only [Law.iid, Law.pi_bind, Law.pi_map, Fintype.card_fin] at h
  have left : (labelled label).bind (switchSample q t) = ((unif (ZMod Q)).iid (Fin n)).bind fun old =>
      (Law.pi fun j => switch q t (old j)).bind fun new => ((label old).bind (switch q t)).map (new, ·) := by
    rw [labelled, unif_fun, Law.bind_bind]
    exact Law.bind_congr _ fun old =>
      (label old).bind_comm (Law.pi fun j => switch q t (old j)) fun b new => (switch q t b).map (new, ·)
  rw [left, labelled, unif_fun]
  exact h

/-- A uniform sample stays uniform. -/
theorem close_switch_unrelated (hT : 1 ≤ T) (wide : T ≤ q * t) (wide' : T ≤ Q * t) (ψ : Law (ZMod Q)) (ψ' : Law (ZMod q)) :
    Close ((n + 1) * (2 * exp (-T ^ 2))) ((unrelatedSample n (plusError ψ)).bind (switchSample q t))
      (unrelatedSample n (plusError ψ')) := by
  have uniform : Close (2 * exp (-T ^ 2)) ((unif (ZMod Q)).bind (switch q t)) (unif (ZMod q)) := by
    simpa using (close_switch_reverse hT wide wide').map Prod.snd
  rw [add_mul, one_mul, unrelatedSample, unrelatedSample, unif_bind_plusError, unif_bind_plusError]
  refine (close_switchSample hT wide wide' _).trans (.bind _ fun new => .map ?_ _)
  simpa only [Law.bind_const] using uniform

omit [NeZero q] in
/-- Given the new vector, the old right-hand side is the old error plus one rounding for each 1 in the secret. -/
theorem close_old_side (hT : 1 ≤ T) (wide : 2 * T ≤ Q * t) (S : Finset (Fin n)) (new : Fin n → ZMod q) :
    Close (S.card * (2 * exp (-T ^ 2)))
      ((Law.pi fun j => switch Q t (new j)).bind fun a => plusError (discreteGaussianMod Q (Q * t)) (∑ j ∈ S, a j))
      (roundMod Q √((Q * t) ^ 2 + S.card * (Q * t) ^ 2) (Q / q * (∑ j ∈ S, (new j).val : ℕ))) := by
  have reorder :
      ((Law.pi fun j => switch Q t (new j)).bind fun a => plusError (discreteGaussianMod Q (Q * t)) (∑ j ∈ S, a j)) =
      convolve (discreteGaussianMod Q (Q * t)) (sumOver S fun j => switch Q t (new j)) := Law.ext' fun F => by
    simp only [plusError, convolve, sumOver, Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    simp only [add_comm]
  have sum := close_sum_of_roundings (q := Q) hT wide wide 0 (fun j => Q / q * (new j).val) S
  rw [zero_add, roundMod_zero] at sum
  rw [reorder, Nat.cast_sum, Finset.mul_sum]
  exact sum

/-- Switching that sum gives the new inner product `k` plus a Gaussian error. -/
theorem close_new_side (hT : 1 ≤ T) (wide : T ≤ q * t) (wide' : 2 * T ≤ Q * t) (w k : ℕ) :
    Close (2 * exp (-T ^ 2)) ((roundMod Q √((Q * t) ^ 2 + w * (Q * t) ^ 2) (Q / q * k)).bind (switch q t))
      (plusError (discreteGaussianMod q (q * t * √(w + 2))) (k : ZMod q)) := by
  have q0 : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have Q0 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have width : 0 < q * t * √(w + 2) := mul_pos (by linarith) (sqrt_pos.2 (by positivity))
  have twice := close_round_round (Q := Q) (q := q) (a := q / Q) (σ₁ := √((Q * t) ^ 2 + w * (Q * t) ^ 2)) hT
    (by field_simp) (wide'.trans ((le_sqrt' (by linarith)).2 (le_add_of_nonneg_right (by positivity)))) wide
    ((mul_le_mul_of_nonneg_right wide' (by positivity)).trans_eq (by field_simp)) width
    (by rw [mul_pow (q * t), mul_pow (q / Q : ℝ), sq_sqrt (by positivity), sq_sqrt (by positivity)]; field_simp; ring)
    (Q / q * k) 0
  have centre : (q / Q * (Q / q * k) : ℝ) = (k : ℤ) + 0 := by rw [add_zero, Int.cast_natCast]; field_simp
  simp only [zero_add] at twice
  rw [centre, roundMod_int_add width, roundMod_zero, Int.cast_natCast] at twice
  exact twice

/-- **A sample for the secret with ones in `S` becomes a sample for the same secret.** Each of the ones contributes a rounding
error, and so do the old error and the last rounding. -/
theorem close_switch_real (hT : 1 ≤ T) (wide : T ≤ q * t) (wide' : 2 * T ≤ Q * t) (S : Finset (Fin n)) :
    Close ((n + (S.card + 1)) * (2 * exp (-T ^ 2)))
      ((realSample (plusError (discreteGaussianMod Q (Q * t))) fun j => if j ∈ S then 1 else 0).bind (switchSample q t))
      (realSample (plusError (discreteGaussianMod q (q * t * √(S.card + 2)))) fun j => if j ∈ S then 1 else 0) := by
  rw [add_mul, add_mul, one_mul]
  refine (close_switchSample hT wide (by linarith) _).trans (.bind _ fun new => .map ?_ _)
  have both := ((close_old_side hT wide' S new).bind_left _).trans (close_new_side hT wide wide' _ _)
  simp only [Nat.cast_sum, ZMod.natCast_zmod_val] at both
  simp only [dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  exact both

end DecodingToLWE
