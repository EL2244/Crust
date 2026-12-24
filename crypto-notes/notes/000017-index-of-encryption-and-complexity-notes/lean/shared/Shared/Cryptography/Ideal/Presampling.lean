import Shared.Cryptography.Ideal.Adaptive
import Shared.Cryptography.Ideal.Simulation

/-!
# Presampling

An attacker with `S` bits of advice about the oracle and `T` queries wins at most twice as often as one without advice who may fix
`S T` answers of the oracle. The method is Unruh's, and this form is due to Coretti, Dodis, Guo and Steinberger. It holds for
every law of the oracle.

The proof plays the game `k` times against the same oracle. The earlier plays fix few answers, so all `k` are won with probability
at most `ε ^ k`. That is small enough to pay for guessing the advice.
-/

noncomputable section
namespace Cryptography

variable {Q R Ω Z : Type} {μ : Law (Q → R)} {P T : ℕ} {ε : ℝ}

/-- A bound that holds whichever `P` answers are fixed also holds on any event that takes `P` queries to decide. -/
theorem HasQueries.ex_ite_le {E : (Q → R) → Bool} (hE : HasQueries E P) {φ : (Q → R) → ℝ}
    (h : ∀ τ, τ.length ≤ P → Possible μ τ → (given μ τ).ex φ ≤ ε) :
    (μ.ex fun O => (if E O then 1 else 0) * φ O) ≤ (μ.ex fun O => if E O then 1 else 0) * ε := by
  obtain ⟨A, hA, e⟩ := hE
  obtain rfl : (A.run ·) = E := funext e
  rw [A.ex_given_trace μ fun b _ O => (if b then 1 else 0) * φ O, ← Law.ex_mul_const]
  refine μ.ex_mono_support fun O hO => ?_
  rw [Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left (h _ (hA.length_trace_le O) ⟨O, hO, A.agrees_trace O⟩) (by split_ifs <;> norm_num)

/-- The probability of winning `k` independent plays against one oracle. -/
theorem ex_pr_pow_le {coins : Law Ω} {win : Ω → (Q → R) → Bool} (queries : ∀ ω, HasQueries (win ω) T)
    (hard : ∀ τ, τ.length ≤ P → Possible μ τ → ((given μ τ).ex fun O => coins.pr (win · O = true)) ≤ ε)
    {k : ℕ} (few : (k - 1) * T ≤ P) : (μ.ex fun O => coins.pr (win · O = true) ^ k) ≤ ε ^ k := by
  have nonneg : 0 ≤ ε := (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _).trans (hard [] P.zero_le (possible_nil μ))
  induction k with
  | zero => simp
  | succ k ih =>
    let all (ω : Fin k → Ω) (O : Q → R) : Bool := decide (∀ i, win (ω i) O = true)
    have power O : coins.pr (win · O = true) ^ k = (coins.iid (Fin k)).ex fun ω => if all ω O then 1 else 0 := by
      rw [← Law.pr_eq]
      simpa [all] using (coins.pr_iid_forall (ι := Fin k) (win · O = true)).symm
    have cheap ω : HasQueries (all ω) P :=
      ((HasQueries.pi fun i => queries (ω i)).map fun b => decide (∀ i, b i = true)).mono (by simpa using few)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih ((Nat.mul_le_mul_right T (by omega)).trans few)) nonneg)
    simp only [pow_succ, power, ← Law.ex_mul_const (coins.iid (Fin k))]
    rw [Law.ex_comm, Law.ex_comm μ, ← Law.ex_mul_const]
    exact Law.ex_mono _ fun ω => (cheap ω).ex_ite_le hard

private theorem ex_pow_le {X : Type} (ν : Law X) {φ : X → ℝ} (h : ∀ x, 0 ≤ φ x) (k : ℕ) :
    ν.ex φ ^ k ≤ ν.ex fun x => φ x ^ k := by
  have mean := ν.ex_nonneg φ h
  induction k with
  | zero => simp
  | succ k ih =>
    have aligned := ν.ex_mono (φ := fun x => φ x ^ k * ν.ex φ + ν.ex φ ^ k * φ x)
      (ψ := fun x => φ x ^ (k + 1) + ν.ex φ ^ (k + 1)) fun x => by
        rw [pow_succ, pow_succ]
        rcases le_total (φ x) (ν.ex φ) with le | le
        · nlinarith [pow_le_pow_left₀ (h x) le k]
        · nlinarith [pow_le_pow_left₀ mean le k]
    rw [Law.ex_add, Law.ex_add, Law.ex_mul_const, Law.ex_const_mul, Law.ex_const, ← pow_succ] at aligned
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih mean]

/-- **Presampling.** The game draws coins `ω`, and with the advice `z` it is won if `win z ω O`. The attacker and the challenger ask `T`
queries together. Suppose that no fixed advice wins with probability above `ε`, whichever `(k - 1) T` answers are fixed. Then
advice that depends on the oracle wins with probability at most `|Z| ^ (1 / k) ε`. -/
theorem presampling_pow [Fintype Z] {coins : Law Ω} {win : Z → Ω → (Q → R) → Bool} {k : ℕ}
    (queries : ∀ z ω, HasQueries (win z ω) T)
    (hard : ∀ z τ, τ.length ≤ (k - 1) * T → Possible μ τ → ((given μ τ).ex fun O => coins.pr (win z · O = true)) ≤ ε)
    (advice : (Q → R) → Z) : (μ.ex fun O => coins.pr (win (advice O) · O = true)) ^ k ≤ Fintype.card Z * ε ^ k :=
  calc _ ≤ μ.ex fun O => coins.pr (win (advice O) · O = true) ^ k := ex_pow_le μ (fun _ => Law.pr_nonneg _ _) k
    _ ≤ μ.ex fun O => ∑ z, coins.pr (win z · O = true) ^ k := μ.ex_mono fun O =>
      Finset.single_le_sum (f := fun z => coins.pr (win z · O = true) ^ k) (fun _ _ => pow_nonneg (Law.pr_nonneg _ _) k)
        (Finset.mem_univ _)
    _ ≤ ∑ _z : Z, ε ^ k := (μ.ex_sum _ _).trans_le (Finset.sum_le_sum fun z _ => ex_pr_pow_le (queries z) (hard z) le_rfl)
    _ = _ := by simp

/-- Presampling with `S` bits of advice and `S T` fixed answers loses a factor of 2. -/
theorem presampling [Fintype Z] {coins : Law Ω} {win : Z → Ω → (Q → R) → Bool} {S : ℕ} (pos : 0 < S)
    (short : Fintype.card Z ≤ 2 ^ S) (queries : ∀ z ω, HasQueries (win z ω) T)
    (hard : ∀ z τ, τ.length ≤ S * T → Possible μ τ → ((given μ τ).ex fun O => coins.pr (win z · O = true)) ≤ ε)
    (advice : (Q → R) → Z) : (μ.ex fun O => coins.pr (win (advice O) · O = true)) ≤ 2 * ε := by
  have nonneg : 0 ≤ ε := (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _).trans
    (hard (advice μ.nonempty.some) [] (Nat.zero_le _) (possible_nil μ))
  refine le_of_pow_le_pow_left₀ pos.ne' (by positivity) ((presampling_pow queries
    (fun z τ le => hard z τ (le.trans (Nat.mul_le_mul_right T (S.sub_le 1)))) advice).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast short) (by positivity)

end Cryptography
