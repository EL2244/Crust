import Shared.Probability.Part
import QuantumEvenMansour.Reductions.Cipher
import QuantumEvenMansour.Reductions.Simulation
import QuantumEvenMansour.Reductions.Cyclic

/-! # From the three models to the two arrangements of rounds

A bound on Δ bounds both the advantage and the probability of finding the key. Every model reduces to two segments, and the
Q1 model also reduces to a single cycle of rounds. -/

namespace QuantumEvenMansour
open Equiv Finset Reduction
open Fintype (card)
open scoped BigOperators
variable {n r q ℓ : ℕ} {Key : Type} [Fintype Key] [Nonempty Key] {model : Model} {k : Key → Fin (r + 1) → Block n} {δ : ℝ}

/-! ## What Δ bounds -/

theorem Reduction.prob_false {Hint : Type} (A : Attacker n r q Hint Bool model) (P E hint) :
    A.prob P E hint false = 1 - A.prob P E hint true := by
  rw [← sum_prob A P E hint, Fintype.sum_bool]; ring

theorem Reduction.realAcceptance_le_one (A : Attacker n r q Key Bool model) : realAcceptance k A ≤ 1 :=
  expect_le univ_nonempty fun K _ => expect_le univ_nonempty fun P _ => by
    linarith [prob_false A P (cipher (k K) P) K, prob_nonneg A P (cipher (k K) P) K false]

theorem gapAtMost_one : GapAtMost model k q 1 := fun A =>
  le_add_of_nonneg_of_le (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (realAcceptance_le_one A))

/-- **Lemma 6.2**, first half. -/
theorem GapAtMost.advantage (h : GapAtMost model k q δ) (hδ : 0 ≤ δ) : AdvantageAtMost model k q (2 * δ) := by
  have oneSided (A : Attacker n r q Key Bool model) : realAcceptance k A - idealAcceptance A ≤ 2 * δ := by
    have real : √(realAcceptance k A) ^ 2 = realAcceptance k A :=
      Real.sq_sqrt (expect_nonneg fun _ _ => expect_nonneg fun _ _ => prob_nonneg A _ _ _ _)
    have ideal : √(idealAcceptance A) ^ 2 = idealAcceptance A :=
      Real.sq_sqrt (expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => prob_nonneg A _ _ _ _)
    have small : √(realAcceptance k A) ≤ 1 := Real.sqrt_le_one.2 (realAcceptance_le_one A)
    linarith [mul_le_mul_of_nonneg_left (h A) (Real.sqrt_nonneg (realAcceptance k A)), mul_le_mul_of_nonneg_left small hδ,
      sq_nonneg (√(realAcceptance k A) - √(idealAcceptance A))]
  intro A
  obtain ⟨B, eq⟩ := exists_processed A id fun _ => not
  have opposite (P E K) : B.prob P E K true = 1 - A.prob P E K true := by
    rw [eq, sum_filter, Fintype.sum_bool, ← prob_false]; simp
  have other := oneSided B
  have own := oneSided A
  simp only [realAcceptance, idealAcceptance, opposite, expect_sub_distrib, Fintype.expect_const] at other own ⊢
  exact abs_le.2 ⟨by linarith, own⟩

/-- A distinguisher can run a search for the key, and accept if the result is the key that it is told. -/
theorem Reduction.exists_checking (k : Key → Fin (r + 1) → Block n) (A : Attacker n r q Unit Key model) :
    ∃ B : Attacker n r q Key Bool model, realAcceptance k B = keyRecovery k A ∧ idealAcceptance B = 1 / card Key := by
  classical
  obtain ⟨B, eq⟩ := exists_processed A (fun _ : Key => ()) fun K guess => decide (guess = K)
  have checks (P E K) : B.prob P E K true = A.prob P E () K := by rw [eq, sum_filter]; simp
  have guess (P E) : 𝔼 K : Key, A.prob P E () K = 1 / card Key := by rw [Fintype.expect_eq_sum_div_card, sum_prob]
  refine ⟨B, by simp only [realAcceptance, checks, keyRecovery], ?_⟩
  rw [idealAcceptance, expect_comm, expect_congr rfl fun _ _ => expect_comm _ _ _]
  simp only [checks, guess, Fintype.expect_const]

/-- **Lemma 6.2**, second half. -/
theorem GapAtMost.keyRecovery (h : GapAtMost model k q δ) : KeyRecoveryAtMost model k q ((δ + 1 / √(card Key)) ^ 2) := by
  intro A
  obtain ⟨B, real, ideal⟩ := exists_checking k A
  have gap := h B
  rw [real, ideal, Real.sqrt_div zero_le_one, Real.sqrt_one, add_comm] at gap
  exact (Real.sqrt_le_iff.1 gap).2

/-! ## The reductions -/

/-- **Lemma 8.2** for the full codebook. -/
theorem TwoSegmentsSecure.fullCodebook (h : TwoSegmentsSecure (fun K => segmentKeys (k K) ℓ 1) ℓ (3 * q) δ) (hδ : 0 ≤ δ)
    (hℓ : 3 ≤ ℓ) (hr : 2 * ℓ ≤ r + 1) : GapAtMost .fullCodebook k q δ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have keys (K : Key) : AreHalves m (cyclicKeys (k K)) (segmentKeys (k K) (m + 1) 1) :=
    ⟨fun _ => rfl, fun c => congrArg (cyclicKeys (k K)) (show c + 1 = 1 + 0 + c by omega),
      fun c => congrArg (cyclicKeys (k K)) (show m + (c + 1) = 1 + (m + 1 - 1) + c by omega)⟩
  intro A
  simp only [realAcceptance, cipher_eq_segment]
  exact cut h hδ keys (by omega) _ (fun K P E => A.prob P E K true) (fun _ _ _ => prob_nonneg A _ _ _ _) fun rest E =>
    accepts_attacker A (fun i => simulable_glue rest i) (shallow_const E).simulable fun _ => ⟨E, rfl⟩

/-- **Lemma 8.2** for the models in which queries to the cipher are counted. We wrap the cipher in two fresh permutations,
and give away the table of the result. A query to the original cipher is then a query to each of these two. -/
theorem TwoSegmentsSecure.countedQueries (h : TwoSegmentsSecure (fun K => segmentKeys (k K) ℓ 0) ℓ (3 * q) δ) (hδ : 0 ≤ δ)
    (hℓ : 3 ≤ ℓ) (hr : 2 * ℓ ≤ r + 3) (counted : model ≠ .fullCodebook) : GapAtMost model k q δ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have keys (K : Key) : AreHalves m (wrappedKeys (k K)) (segmentKeys (k K) (m + 1) 0) :=
    ⟨fun _ => rfl, fun c => congrArg (cyclicKeys (k K)) (show c = 0 + 0 + c by omega),
      fun c => congrArg (cyclicKeys (k K)) (show m + c = 0 + (m + 1 - 1) + c by omega)⟩
  intro A
  have wrapped := cut (R := r + 2) h hδ keys (by omega) (fun _ => 1)
    (fun K P E => A.prob (fun i => P i.succ.castSucc) ((P (Fin.last (r + 1)))⁻¹ * E * (P 0)⁻¹) K true)
    (fun _ _ _ => prob_nonneg A _ _ _ _) fun rest E =>
    accepts_attacker A (fun i => simulable_glue rest (i + 1))
      (((shallow_glue rest (i := r + 1) (by omega)).inv.mul_const E).mul (shallow_glue rest (i := 0) (by omega)).inv)
      fun codebook => (counted codebook).elim
  have inner (f : (Fin r → Perm (Block n)) → ℝ) :
      𝔼 P : Fin (r + 2) → Perm (Block n), f (fun i => P i.succ.castSucc) = 𝔼 P : Fin r → Perm (Block n), f P :=
    expect_comp_of_uniform (law_restrict ((Fin.castSucc_injective _).comp (Fin.succ_injective _))) f
  have table (σ τ : Perm (Block n)) (f : Perm (Block n) → ℝ) :
      𝔼 E : Perm (Block n), f (σ * E * τ) = 𝔼 E : Perm (Block n), f E :=
    expect_comp ((Equiv.mulLeft σ).trans (Equiv.mulRight τ)) f
  simp only [one_mul, unwrap] at wrapped
  rwa [expect_congr rfl fun K _ => inner fun P => A.prob P (cipher (k K) P) K true,
    expect_congr rfl fun (K : Key) _ => (expect_congr rfl fun (P : Fin (r + 2) → Perm (Block n)) _ =>
      table (P (Fin.last (r + 1)))⁻¹ (P 0)⁻¹ fun E => A.prob (fun i => P i.succ.castSucc) E K true).trans
      (inner fun P => 𝔼 E : Perm (Block n), A.prob P E K true)] at wrapped

/-- In the Q1 model the whole cipher is one segment, which its transcript closes into a cycle. -/
theorem CycleSecure.q1 (h : CycleSecure (fun K => cyclicKeys (k K)) r (2 * q) δ) : GapAtMost .Q1 k q δ := by
  intro A
  obtain ⟨ι, _, ψ, M, computable, contraction, eq⟩ := exists_computableQ1 A
  simp only [realAcceptance, idealAcceptance, eq, cipher_eq_segment]
  exact h ι ι ψ M computable contraction

end QuantumEvenMansour
