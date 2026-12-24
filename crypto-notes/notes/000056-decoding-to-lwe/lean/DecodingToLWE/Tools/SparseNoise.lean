import DecodingToLWE.Preliminaries.Reductions.Hardness
import DecodingToLWE.Tools.Carries

/-! # LPN modulo a power of two (Section 2.1 and Corollary 7.7)

Take one instance of LPN for each binary digit, all with the same matrix, and add them up with the weights `2 ^ j`. By the lemma
on carries the sum looks uniform. It is a system of equations modulo `2 ^ J` whose errors are sparse but large. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card
variable {M κ : Type} [Fintype M] [Fintype κ] {J Q : ℕ} (β : Law (ZMod 2))

/-- **Definition 7.6.** A residue whose `J` binary digits are independent samples of `β`. -/
def sparseNoise (Q J : ℕ) : Law (ZMod Q) := total fun j : Fin J => (fun b => 2 ^ j.val • bit Q b) <$> β

theorem sparseNoise_rate : (sparseNoise β Q J).pr (· ≠ 0) ≤ J * β.pr (· ≠ 0) := by
  refine (pr_total_ne (δ := β.pr (· ≠ 0)) fun j => ?_).trans (by rw [Fintype.card_fin])
  rw [pr_map]
  exact pr_mono fun b ne zero => ne (by simp [zero, bit])

/-- One digit: equations with the matrix `A`, a fresh secret and errors 0 and 1, evaluated modulo `Q`. -/
def oneDigit [NeZero Q] (A : Matrix M κ (ZMod Q)) : Law (M → ZMod Q) := do
  let x ← unif (κ → ZMod Q)
  let e ← iid β M
  pure (A *ᵥ x + fun i => bit Q (e i))

/-- Modulo 2 it is an instance of LPN. The higher digits of the matrix are no help, since the reduction can draw them itself. -/
theorem oneDigit_parity {L : ℕ} [NeZero Q] (even : 2 ∣ Q) (small : 2 * Q ≤ L) :
    Tight (gates L) (uniformEquations (ZMod 2) M κ (iid β M)).adv
      (given (unif (Matrix M κ (ZMod Q))) fun A => (fun v i => ((v i).val : ZMod 2)) <$> oneDigit β A).adv
      (#M * (3 * #κ + 1)) := by
  obtain ⟨π, parity⟩ : ∃ π : ZMod Q →+* ZMod 2, ∀ a : ZMod Q, (a.val : ZMod 2) = π a := ⟨ZMod.castHom even _, ZMod.natCast_val⟩
  have parity_bit := Carries.map_bit π
  -- Correct the parities of a uniform matrix `U` to those of the given matrix.
  let lift (A : Matrix M κ (ZMod 2)) (U : Matrix M κ (ZMod Q)) := U + (A - U.map π).map (bit Q)
  have lifted (F : Matrix M κ (ZMod 2) → Matrix M κ (ZMod Q) → ℝ) :
      ((unif _).ex fun A => (unif _).ex fun U => F A (lift A U)) = (unif (Matrix M κ (ZMod Q))).ex fun A => F (A.map π) A := by
    rw [← ex_unif_corrected (fun U : Matrix M κ (ZMod Q) => U.map π) (·.map (bit Q)) fun A => F (A.map π) A]
    exact ex_congr fun A => ex_congr fun U => congrArg (F · _) (by ext i j; simp [parity_bit])
  have efficient : Fn (gates L) (fun p : Samples (ZMod 2) M κ × Matrix M κ (ZMod Q) => lift p.1.1 p.2) (#M * (#κ * 2 + 1)) :=
    Fn.matrix (c := 1) fun i j => Fn.op₂ (fun a u => u + bit Q (a - π u))
      (Gates.fn₂ _ (by simpa only [ZMod.card] using small) (by rw [ZMod.card]; omega))
      (Fn.entry (i := i) (j := j) Fn.id.fst.fst) (Fn.entry (i := i) (j := j) Fn.id.snd)
  refine Reduces.of_maps (f := fun p => unif _ >>= fun U => pure (lift p.1 U, p.2))
    (Prog.le (Prog.bind (Prog.draw _) (efficient.pair Fn.id.fst.snd)) (by cost))
    (ext_ex fun F => ?real) (ext_ex fun F => ?uniform)
  all_goals simp only [uniformEquations, noisyEquations, given, oneDigit, ex_bind, ex_pure, ex_map]
  case uniform => exact (ex_congr fun A => ex_comm _ _ _).trans (lifted fun _ A => (unif _).ex fun y => F (A, y))
  case real =>
    refine (ex_congr fun A => (ex_congr fun x => ex_comm _ _ _).trans (ex_comm _ _ _)).trans
      ((lifted fun A₂ A => (unif _).ex fun x => (iid β M).ex fun e => F (A, A₂ *ᵥ x + e)).trans (ex_congr fun A => ?_))
    rw [← ex_unif_onto (fun (x : κ → ZMod Q) j => π (x j)) (fun _ _ => funext fun _ => map_add π _ _)
      (ZMod.ringHom_surjective π).comp_left]
    refine ex_congr fun x => ex_congr fun e => congrArg (fun y => F (A, y)) (funext fun i => ?_)
    rw [parity]
    simp only [Pi.add_apply, map_add, π.map_mulVec, parity_bit, Function.comp_def]

/-- The weighted sum of the digits has a uniform secret and sparse noise. -/
theorem sum_of_digits (pos : J ≠ 0) :
    (given (unif (Matrix M κ (ZMod (2 ^ J)))) fun A => total fun j : Fin J => (2 ^ j.val • ·) <$> oneDigit β A)
      = uniformEquations _ M κ (iid (sparseNoise β (2 ^ J) J) M) := by
  refine Decision.ext (ext_ex fun F => ?_) rfl
  have secrets : Function.Surjective fun x : Fin J → κ → ZMod (2 ^ J) => ∑ j, 2 ^ j.val • x j := fun x =>
    ⟨fun j => if j = ⟨0, by omega⟩ then x else 0, by simp⟩
  have errors (χ : Fin J → Law (ZMod (2 ^ J))) : iid (total χ) M = total fun j => iid (χ j) M := ext_ex fun G => by
    simp only [total, iid]
    rw [pi_map (fun _ : M => pi χ) fun _ v => ∑ i, v i, ex_map, ex_map, ex_pi_swap]
    exact ex_congr fun v => congrArg G (funext fun i => (Finset.sum_apply _ _ _).symm)
  rw [sparseNoise, errors]
  simp only [given, uniformEquations, noisyEquations, total, oneDigit, ← bind_pure_comp, bind_assoc, pure_bind, iid,
    pi_bind, pi_pure, pi_unif, ex_bind, ex_pure]
  refine ex_congr fun A => ?_
  rw [← ex_unif_onto _ (fun x y => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]) secrets]
  refine ex_congr fun x => ex_congr fun e => congrArg (fun y => F (A, y)) ?_
  simp only [smul_add, Finset.sum_add_distrib, mulVec_sum, mulVec_smul]
  rfl

/-- **Corollary 7.7** (Liu, Wang, Yang and Yu). If LPN is hard, then so are equations with sparse noise modulo a power of two. The
number `K` bounds all sizes. -/
theorem sparseNoise_hard [Subroutines] [NeZero Q] {K : ℕ} (lpn : ProgramHard (uniformEquations _ M κ (iid β M)).adv (K ^ 60))
    (power : 2 ^ J = Q) (pos : J ≠ 0) (two : 2 ≤ K) (hQ : Q ≤ K) (hM : #M ≤ K) (hκ : #κ ≤ K) :
    ProgramHard (uniformEquations _ M κ (iid (sparseNoise β Q J) M)).adv K := by
  subst power
  have hJ : J ≤ K := Nat.lt_two_pow_self.le.trans hQ
  have := Gates.arith (L := K ^ 4) (2 ^ J) (by poly) (by poly)
  have digit := lpn.tight (L' := K ^ 50) (oneDigit_parity β (dvd_pow_self 2 pos) (by poly)) (by positivity) (by poly)
  have efficient : Prog (gates (K ^ 4)) (oneDigit (M := M) (κ := κ) (Q := 2 ^ J) β) (K ^ 20) := by
    have cast : Fn (gates (K ^ 4)) (bit (2 ^ J)) 1 := Gates.fnMod _ (by poly) (by poly) le_rfl
    unfold oneDigit; wire [cast]; simp only [cells_array, cells_atom]; poly
  rw [← sum_of_digits β pos]
  refine ProgramHard.ofFrom (carries _ J _ M _ (fun _ => oneDigit β) _ fun _ => efficient) (fun _ => digit) (by poly) (by poly) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_inv_le_inv (by omega) (by poly)

end DecodingToLWE
