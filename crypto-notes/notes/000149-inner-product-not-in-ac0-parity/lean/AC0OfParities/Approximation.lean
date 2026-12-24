import AC0OfParities.Statements
import AC0OfParities.Approximation.OneGate

/-!
# Small circuits have probabilistic polynomials (Lemma 2.2)

Each gate gets its own random polynomial, a product of at most `2ℓ` trials, and these are substituted into one another. Degrees
multiply along the depth, and errors add up over the gates.

Two savings give the exponent `1 / (4h - 4)` of Section 5. A gate at the bottom reads no other gate, so each of its trials has
degree 1. And if a constant error will do, three trials are enough for the gate at the top.
-/

noncomputable section

namespace AC0OfParities

open Complexity Finset

variable {Ω : Type} {A : Set (Ω → ZMod 2)} {f : Ω → ZMod 2} {ℓ h n w w' : ℕ} {ε ε' : ℝ}

namespace HasProbabilisticPolynomial

theorem mono (hf : HasProbabilisticPolynomial A f w ε) (hw : w ≤ w') (hε : ε ≤ ε') : HasProbabilisticPolynomial A f w' ε' :=
  let ⟨μ, degree, error⟩ := hf
  ⟨μ, fun P hP => HasDegreeLEIn.mono (degree P hP) hw, fun z => (error z).trans hε⟩

/-- An input is its own polynomial. -/
theorem input (hf : f ∈ A) : HasProbabilisticPolynomial A f 1 0 := by
  refine ⟨.pure fun z => (f z).val, fun P hP => ?_, fun z => by simp [Law.pr_pure]⟩
  rw [Law.support_pure, mem_singleton] at hP
  exact hP ▸ HasDegreeLEIn.coord (⟨f, hf⟩ : A)

end HasProbabilisticPolynomial

/-! ## Substituting the gates into one another -/

/-- Replace the entries of `v` in order, the entry `j` by the value of `R j` on the current entries. We will start from
the true values only for convenience: a gate reads only earlier entries, which have been replaced. -/
def substitute (R : Fin n → (Fin n → ℤ) → ℤ) (v : Fin n → ℤ) (j : Fin n) : ℤ :=
  R j fun i => if i < j then substitute R v i else v i
termination_by j.val

/-- If no `R j` errs on the true values, substitution gives the true values. -/
theorem substitute_eq {R : Fin n → (Fin n → ℤ) → ℤ} {v : Fin n → ℤ} (right : ∀ j, R j v = v j) (j : Fin n) :
    substitute R v j = v j := by
  rw [substitute, ← right j]
  congr 1
  funext i
  split_ifs
  exacts [substitute_eq right i, rfl]
termination_by j.val

section
variable (C : Circuit A Unit) {level t : Fin C.size → ℕ} (below : ∀ j a i, C.arg j a = .gate i → level i < level j)
include below

/-- Each trial of a gate on level `0, 1, 2, …` has degree at most `1, 10ℓ², (10ℓ²)², …`. -/
theorem isPolynomialIn_substitute (hℓ : 1 ≤ ℓ) (ht : ∀ j, t j ≤ 2 * ℓ) {R : Fin C.size → Ω → (Fin C.size → ℤ) → ℤ}
    (hR : ∀ j, RaisesDegree C j (R j) fun d => t j * (1 + 4 * ℓ * d)) :
    ∀ j, IsPolynomialIn A (fun z => substitute (R · z) (gateValue C z) j) (t j * (10 * ℓ ^ 2) ^ level j) := by
  refine C.gate_induction fun j ih => ?_
  have raise (d) (hd : ∀ a i, C.arg j a = .gate i → t i * (10 * ℓ ^ 2) ^ level i ≤ d) :
      IsPolynomialIn A (fun z => substitute (R · z) (gateValue C z) j) (t j * (1 + 4 * ℓ * d)) := by
    unfold substitute
    refine hR j _ d fun a i read => ?_
    simp only [C.acyclic j a i read, ite_true]
    exact HasDegreeLEIn.mono (ih a i read) (hd a i read)
  have pos : 0 < 10 * ℓ ^ 2 := by positivity
  rcases e : level j with _ | k
  · exact raise 0 fun a i read => absurd (below j a i read) (by omega)
  · refine HasDegreeLEIn.mono (raise (2 * ℓ * (10 * ℓ ^ 2) ^ k) fun a i read => ?_) (Nat.mul_le_mul_left _ ?_)
    · exact Nat.mul_le_mul (ht i) (Nat.pow_le_pow_right pos (by have := below j a i read; omega))
    · have : 0 < ℓ ^ 2 * (10 * ℓ ^ 2) ^ k := by positivity
      rw [pow_succ _ k]
      linarith

/-- With `t i` trials at the gate `i`, the error is at most `∑ i, 1 / 2 ^ t i`. -/
theorem hasProbabilisticPolynomial_gate (hA : SumClosed A) (gates : C.Over .andOr) (size : C.size ≤ 2 ^ ℓ) (hℓ : 1 ≤ ℓ)
    (ht : ∀ j, t j ≤ 2 * ℓ) (j : Fin C.size) :
    HasProbabilisticPolynomial A (fun z => ofBool (C.value (fun a => toBool (a.1 z)) j)) (t j * (10 * ℓ ^ 2) ^ level j)
      (∑ i, 1 / 2 ^ t i) := by
  choose μ degree error using fun i => exists_gate_approximation C hA size (gates i) (t i)
  refine ⟨(Law.pi μ).map fun R z => substitute (R · z) (gateValue C z) j, fun P hP => ?_, fun z => ?_⟩
  · obtain ⟨R, hR, rfl⟩ := Law.mem_support_map.1 hP
    exact isPolynomialIn_substitute C below hℓ ht (fun i => degree i _ (Law.mem_support_pi.1 hR i)) j
  · calc _ ≤ (Law.pi μ).pr fun R => ∃ i, R i z (gateValue C z) ≠ gateValue C z i :=
          (Law.pi μ).pr_mono fun R wrong => not_forall.1 fun right => wrong (substitute_eq right j)
      _ ≤ ∑ i, (Law.pi μ).pr fun R => R i z (gateValue C z) ≠ gateValue C z i := Law.pr_exists_le _ _
      _ ≤ _ := sum_le_sum fun i _ => (Law.pr_pi_apply μ i _).trans_le (error i z)

end

/-! ## The number of trials -/

namespace HasCircuit

/-- The output of a circuit is an input or a gate. -/
theorem input_or_gate {s : ℕ} (hf : HasCircuit A f s h) (hA : SumClosed A) : f ∈ A ∨ ∃ (C : Circuit A Unit) (j : Fin C.size),
    C.Over .andOr ∧ C.size ≤ s ∧ C.DepthAtMost h ∧ f = fun z => ofBool (C.value (fun a => toBool (a.1 z)) j) := by
  obtain ⟨g, ⟨C, gates, size, depth, eval⟩, eq⟩ := hf
  obtain rfl : f = fun z => ofBool (C.wire (fun a => toBool (a.1 z)) (C.out ())) := by
    simp only [← C.eval_eq, eval, eq, ofBool_toBool]
  rcases C.out () with a | b | j
  exacts [.inl (by simp), .inl (hA.const_mem (ofBool b)), .inr ⟨C, j, gates, size, depth, rfl⟩]

/-- Use `t` trials at the output gate, and `2ℓ` trials at each of the others. -/
theorem hasProbabilisticPolynomial_of_trials (hf : HasCircuit A f (2 ^ ℓ) (h + 1)) (hA : SumClosed A) {t : ℕ} (pos : 1 ≤ t)
    (ht : t ≤ 2 * ℓ) : HasProbabilisticPolynomial A f (t * (10 * ℓ ^ 2) ^ h) (1 / 2 ^ ℓ + (1 / 2 ^ t - 1 / 2 ^ (2 * ℓ))) := by
  have hℓ : 1 ≤ ℓ := by omega
  obtain input | ⟨C, j, gates, size, ⟨level, below⟩, rfl⟩ := hf.input_or_gate hA
  · refine (HasProbabilisticPolynomial.input input).mono (Nat.succ_le_of_lt (by positivity)) (add_nonneg (by positivity) ?_)
    exact sub_nonneg.2 (one_div_pow_le_one_div_pow_of_le one_le_two ht)
  refine (hasProbabilisticPolynomial_gate C (level := (level ·)) (t := fun i => if i = j then t else 2 * ℓ) below hA gates size hℓ
    (fun i => by split_ifs <;> omega) j).mono ?_ ?_
  · rw [ite_eq_left rfl]
    exact Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (level j).2))
  · calc _ = ∑ i, (1 / 2 ^ (2 * ℓ) + if i = j then 1 / 2 ^ t - 1 / 2 ^ (2 * ℓ) else 0 : ℝ) :=
          sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = C.size * (1 / 2 ^ (2 * ℓ)) + (1 / 2 ^ t - 1 / 2 ^ (2 * ℓ)) := by simp [sum_add_distrib]
      _ ≤ 2 ^ ℓ * (1 / 2 ^ (2 * ℓ)) + (1 / 2 ^ t - 1 / 2 ^ (2 * ℓ)) := by gcongr; exact_mod_cast size
      _ = _ := by rw [two_mul, pow_add]; field_simp

/-- **Lemma 2.2**, for any inputs that are closed under sums. -/
theorem hasProbabilisticPolynomial (hf : HasCircuit A f (2 ^ ℓ) h) (hA : SumClosed A) (hℓ : 1 ≤ ℓ) :
    HasProbabilisticPolynomial A f ((10 * ℓ ^ 2) ^ h) (1 / 2 ^ ℓ) := by
  rcases h with _ | h
  · obtain input | ⟨C, j, -, -, ⟨level, -⟩, -⟩ := hf.input_or_gate hA
    exacts [(HasProbabilisticPolynomial.input input).mono le_rfl (by positivity), (level j).elim0]
  · refine (hf.hasProbabilisticPolynomial_of_trials hA (by omega) le_rfl).mono ?_ (by simp)
    rw [pow_succ' _ h]
    exact Nat.mul_le_mul_right _ (by nlinarith)

/-- For error 1/4, the savings at the top and bottom gates are worth one whole level. -/
theorem hasProbabilisticPolynomial_quarter (hf : HasCircuit A f (2 ^ ℓ) (h + 1)) (hA : SumClosed A) (hℓ : 3 ≤ ℓ) :
    HasProbabilisticPolynomial A f (3 * (10 * ℓ ^ 2) ^ h) (1 / 4) := by
  refine (hf.hasProbabilisticPolynomial_of_trials hA (t := 3) (by omega) (by omega)).mono le_rfl ?_
  have : (1 / 2 ^ ℓ : ℝ) ≤ 1 / 2 ^ 3 := one_div_pow_le_one_div_pow_of_le one_le_two hℓ
  have : (0 : ℝ) ≤ 1 / 2 ^ (2 * ℓ) := by positivity
  linarith

end HasCircuit

/-- **Lemma 2.2.** -/
theorem circuits_have_polynomials : CircuitsHavePolynomials :=
  fun V _ _ _ hℓ hC => hC.hasProbabilisticPolynomial (sumClosed_polynomials V 1) hℓ

end AC0OfParities
