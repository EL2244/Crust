import DecodingToLWE.Definitions.Problems
import DecodingToLWE.GaussianErrors.Compensation
import DecodingToLWE.Samples.Reductions

/-! # From small errors to rounding (Lemma 12.1)

For each LWE sample the reduction draws a residue z, and a sign that points from z towards the middle of its rounding interval.
Then z ± e is rounded like z for every small error e, so the reduction knows the rounding of z ± e without knowing e. For a
suitable law of z, the residue z ± e is uniform, and the sample expresses it as an affine function of the secret. -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography Matrix
variable {Q p n L K : ℕ} [NeZero Q] {χ : Law ℕ}

/-- The label of learning with rounding. -/
def roundedTo (p : ℕ) {q : ℕ} (z : ZMod q) : Law (ZMod p) := .pure (roundDown p z)

/-- Rounding may start from any representative. -/
theorem roundDown_intCast (z : ℤ) : roundDown p (z : ZMod Q) = ((p * z / Q : ℤ) : ZMod p) := by
  have : ((p * (z : ZMod Q).val / Q : ℕ) : ℤ) = p * z / Q + p * -(z / Q) := by
    rw [Int.natCast_ediv, Nat.cast_mul, ZMod.val_intCast, Int.emod_def,
      ← Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 (NeZero.ne Q))]
    congr 1; ring
  rw [roundDown, ← Int.cast_natCast, this]
  simp

/-- In a rounding interval of length `2 L`, there is room for `L` steps in one of the two directions. -/
theorem exists_sign (long : 2 * L * p ≤ Q) (z : ZMod Q) :
    ∃ sign : ZMod Q, (sign = 1 ∨ sign = -1) ∧ ∀ e : ℕ, e ≤ L → roundDown p (z + sign * e : ZMod Q) = roundDown p z := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  have Q0 : (0 : ℤ) < Q := Int.natCast_pos.2 (NeZero.pos Q)
  have same (d : ℤ) (low : 0 ≤ p * k % Q + p * d) (high : p * k % Q + p * d < Q) :
      roundDown p ((k + d : ℤ) : ZMod Q) = roundDown p (k : ZMod Q) := by
    rw [roundDown_intCast, roundDown_intCast,
      show p * (k + d) = p * k % Q + p * d + Q * (p * k / Q) by rw [Int.emod_def]; ring,
      Int.add_mul_ediv_left _ _ Q0.ne', Int.ediv_eq_zero_of_lt low high, zero_add]
  have low := Int.emod_nonneg (p * k) Q0.ne'
  have high := Int.emod_lt_of_pos (p * k) Q0
  have step (e : ℕ) (he : e ≤ L) : (0 : ℤ) ≤ p * e ∧ (p * e : ℤ) ≤ p * L := ⟨by positivity, by gcongr⟩
  have long : (2 * L * p : ℤ) ≤ Q := by exact_mod_cast long
  rcases lt_or_ge (p * k % Q + p * L : ℤ) Q with room | room
  · exact ⟨1, .inl rfl, fun e he => by simpa using same e (by linarith [step e he]) (by linarith [step e he])⟩
  · exact ⟨-1, .inr rfl, fun e he => by simpa using same (-e) (by linarith [step e he]) (by linarith [step e he])⟩

/-- A random residue `z` with a sign, such that z ± e is uniform for an error `e` from `χ`, and is rounded like `z`. -/
structure Offset (Q p : ℕ) [NeZero Q] (χ : Law ℕ) where
  draw : Law (ZMod Q)
  sign : ZMod Q → ZMod Q
  sign_mul_self : ∀ z, sign z * sign z = 1
  stays : ∀ z, ∀ e : ℕ, e ∈ χ.support → roundDown p (z + sign z * e : ZMod Q) = roundDown p z
  uniform : (draw.bind fun z => χ.map fun e : ℕ => z + sign z * e) = unif (ZMod Q)

/-- **Lemma 12.1**, for all rounding intervals at once. The errors are bounded, so the result is exactly uniform. -/
theorem exists_offset (bounded : ∀ e ∈ χ.support, e ≤ L) (long : 2 * L * p ≤ Q) (rare : χ.pr (· ≠ 0) ≤ 1 / 8) :
    Nonempty (Offset Q p χ) := by
  choose sign unit stays using exists_sign long
  obtain ⟨offset, close⟩ := exists_compensation (γ := unif (ZMod Q)) (χ := χ) (move := fun z e => z + sign z * e) (C := 2)
    (η := 0) (by simp) one_le_two (by linarith)
    (fun e _ y _ => (Law.pr_le_add _ (F := (· = y - e)) (G := (· = y + e)) fun z hz =>
      (unit z).imp (fun h => by rw [← hz, h]; ring) fun h => by rw [← hz, h]; ring).trans_eq
      (by rw [pr_unif_eq, pr_unif_eq, mass_unif, two_mul]))
    fun _ _ => (Law.pr_eq_zero _ fun _ => not_not.2 (mem_support_unif _)).le
  exact ⟨offset, sign, fun z => by rcases unit z with h | h <;> simp [h], fun z e he => stays z e (bounded e he),
    close_zero_iff.1 (close.mono (by simp))⟩

/-! ## The reduction -/

theorem isProj_vecCons {R : Type} [Bits R] : IsProj fun v : R × (Fin n → R) => vecCons v.1 v.2 :=
  IsProj.cons IsProj.id.fst IsProj.id.snd

theorem ex_unif_vecCons (F : (Fin (n + 1) → ZMod Q) → ℝ) :
    (unif _).ex F = (unif (Fin n → ZMod Q)).ex fun a => (unif (ZMod Q)).ex fun b => F (vecCons b a) :=
  (congrArg (·.ex F) (law_finCons fun v : Fin (n + 1) → ZMod Q => v)).trans
    ((unif (ZMod Q)).ex_comm (unif (Fin n → ZMod Q)) fun b a => F (vecCons b a))

namespace Offset
variable (o : Offset Q p χ)

/-- The LWE sample (a, b) becomes the vector (z ± b, ∓ a), labelled with the rounding of `z`. Its inner product with (1, x) is
z ± e. -/
def rounded (z : ZMod Q) (s : Sample Q n (ZMod Q)) : Sample Q (n + 1) (ZMod p) :=
  (vecCons (s.2 * o.sign z + z) fun j => s.1 j * -o.sign z, roundDown p z)

private theorem flip (z : ZMod Q) : law (fun (a : Fin n → ZMod Q) j => a j * -o.sign z) = unif _ :=
  law_bijective <| Function.Involutive.bijective fun a => funext fun j => by simp [mul_assoc, o.sign_mul_self]

/-- The reduction knows the rounding of a uniform residue that it does not know. -/
theorem ex_known (G : ZMod Q → ZMod p → ℝ) :
    (o.draw.ex fun z => χ.ex fun e => G (z + o.sign z * e) (roundDown p z)) =
      (unif (ZMod Q)).ex fun u => G u (roundDown p u) := by
  rw [← o.uniform]
  exact o.draw.ex_congr fun z => χ.ex_congr_support fun e he => congrArg (G _) (o.stays z e he).symm

/-- A sample of LWE for the secret `x` becomes a sample of rounding for the secret (1, x). -/
theorem real (x : Fin n → ZMod Q) :
    ((realSample (plusError (χ.map Nat.cast)) x).bind fun s => o.draw.map (o.rounded · s)) =
      realSample (roundedTo p) (vecCons 1 x) := Law.ext' fun F => by
  simp only [realSample, labelled, plusError, roundedTo, rounded, Law.ex_bind, Law.ex_map, Law.ex_pure]
  calc _ = o.draw.ex fun z => (unif (Fin n → ZMod Q)).ex fun a => χ.ex fun e =>
          F (vecCons (z + o.sign z * e - a ⬝ᵥ x) a, roundDown p z) := by
        refine ((Law.ex_congr _ fun a => Law.ex_comm ..).trans (Law.ex_comm ..)).trans (o.draw.ex_congr fun z => ?_)
        refine Eq.trans ?_ (ex_unif_comp (o.flip z) _)
        refine Law.ex_congr _ fun a => χ.ex_congr fun e => ?_
        have : (fun j => a j * -o.sign z) ⬝ᵥ x = a ⬝ᵥ x * -o.sign z := by
          simp only [dotProduct, Finset.sum_mul, mul_right_comm _ (-o.sign z)]
        exact congrArg (fun b => F (vecCons b _, _)) (by rw [this]; ring)
    _ = (unif (Fin n → ZMod Q)).ex fun a => (unif (ZMod Q)).ex fun u => F (vecCons (u - a ⬝ᵥ x) a, roundDown p u) :=
        (Law.ex_comm ..).trans (Law.ex_congr _ fun a => o.ex_known fun u y => F (vecCons (u - a ⬝ᵥ x) a, y))
    _ = _ := by
        rw [ex_unif_vecCons]
        refine Law.ex_congr _ fun a => (ex_unif_comp (law_add_right (a ⬝ᵥ x)) _).symm.trans ?_
        simp only [add_sub_cancel_right, cons_dotProduct_cons, mul_one]

/-- A uniform right-hand side hides `z`. -/
theorem unrelated (ψ : Law (ZMod Q)) :
    ((unrelatedSample n (plusError ψ)).bind fun s => o.draw.map (o.rounded · s)) =
      unrelatedSample (q := Q) (n + 1) (roundedTo p) := Law.ext' fun F => by
  simp only [unrelatedSample, unif_bind_plusError]
  simp only [labelled, roundedTo, rounded, Law.ex_bind, Law.ex_map, Law.ex_pure]
  calc _ = o.draw.ex fun z => (unif (Fin (n + 1) → ZMod Q)).ex fun a => F (a, roundDown p z) := by
        refine ((Law.ex_congr _ fun a => Law.ex_comm ..).trans (Law.ex_comm ..)).trans (o.draw.ex_congr fun z => ?_)
        have shift : law (fun b : ZMod Q => b * o.sign z + z) = unif _ := law_bijective <| (Equiv.addRight z).bijective.comp
          (Function.Involutive.bijective (f := (· * o.sign z)) fun b => by simp [mul_assoc, o.sign_mul_self])
        rw [ex_unif_vecCons]
        refine Eq.trans ?_ (ex_unif_comp (o.flip z) _)
        exact Law.ex_congr _ fun a => ex_unif_comp shift fun b => F (vecCons b fun j => a j * -o.sign z, roundDown p z)
    _ = _ := (Law.ex_comm ..).trans (Law.ex_congr _ fun a => by simpa only [Law.ex_const] using o.ex_known fun _ y => F (a, y))

theorem efficient [NeZero p] (bounds : Bounds K Q (n + 1)) (z : ZMod Q) : HasCirc (o.rounded (n := n) z) (K ^ 20) := by
  have ⟨_, _, _, _⟩ := bounds
  have : n ≤ K := by omega
  have first := bounds.add (bounds.mul_const ((IsProj.id (α := Sample Q n (ZMod Q))).snd.hasCirc (s := 0)) (o.sign z))
    ((IsProj.const z).hasCirc (s := 0))
  have rest := HasCirc.pi_const (f := fun (s : Sample Q n (ZMod Q)) j => s.1 j * -o.sign z) fun j =>
    bounds.mul_const (((IsProj.apply j).comp IsProj.id.fst).hasCirc (s := 0)) _
  exact ((isProj_vecCons.comp_circ (first.prodMk rest)).prodMk ((IsProj.const (roundDown p z)).hasCirc (s := 0))).mono (by poly)

end Offset

/-- **From small errors to rounding.** The rounding intervals are at least twice as long as almost every error. -/
theorem Attackers.CannotLearn.to_rounding [NeZero p] {𝒜 : Attackers} {secret : Law (Fin n → ZMod Q)}
    (h : 𝒜.CannotLearn secret (plusError (χ.map Nat.cast)) (K ^ 50)) (bounds : Bounds K Q (n + 1)) (le : p ≤ Q)
    (long : 2 * L * p ≤ Q) (rare : χ.pr (1 ≤ ·) ≤ 1 / 8) (negligible : χ.pr (L ≤ ·) ≤ 1 / (K ^ 4 : ℕ)) :
    𝒜.CannotLearn (secret.map (vecCons 1)) (roundedTo p) K := by
  obtain ⟨χ', bounded, nonzero, cut⟩ := exists_bounded_errors χ L
  obtain ⟨o⟩ := exists_offset bounded long (nonzero.trans rare)
  refine h.reduce bounds (bounds.len_le le) (.pure ()) o.draw (fun _ => o.rounded) (fun _ => vecCons 1)
    (fun _ => o.efficient bounds) (.of_eq rfl (by positivity)) (fun _ x _ => ?_) fun _ => .of_eq (o.unrelated _) (by positivity)
  rw [← o.real x]
  exact ((close_realSample (cut.map Nat.cast) x).bind_left _).mono negligible

end DecodingToLWE
