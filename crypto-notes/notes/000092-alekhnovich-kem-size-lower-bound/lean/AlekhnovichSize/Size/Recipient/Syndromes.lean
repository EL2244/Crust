import AlekhnovichSize.Size.Recipient.Experiment
import AlekhnovichSize.Background.Columns
import Shared.Cryptography.Noise.LPN

/-!
# The syndromes say nothing about the noise (Lemma A.7)

Reveal a column `R f` of the noise whose probability is not tiny. An attacker on the decoding problem could have guessed it,
so `f` is still hard to find. By the reduction from search to decision (Lemma A.6, which is in the shared library), its
syndrome still looks like a random string. So it makes little difference to the recipient if all the syndromes are swapped for
random strings.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Matrix

/-- Conditioning the error on an event of probability `ρ` makes decoding easier by a factor of at most `1 / ρ`. -/
theorem decoding_hard_given {n r S : ℕ} {ε ρ : ℝ} {χ : Law (Str n)} {E : Str n → Prop}
    (hard : Unpredictable (syndromeDecoding r χ) S ε) (pos : 0 < ρ) (likely : ρ ≤ χ.pr E) :
    Unpredictable (syndromeDecoding r (χ.cond E)) S (ε / ρ) := fun find small => by
  refine le_trans ?_ (div_le_div_of_nonneg_right (hard find small) pos.le)
  simp only [syndromeDecoding, Law.pr_bind, Law.pr_map, ← Law.ex_div_const]
  exact Law.ex_mono _ fun H =>
    (Law.pr_cond_le (pos.trans_le likely) _).trans (div_le_div_of_nonneg_left (Law.pr_nonneg ..) pos likely)

namespace AlekhnovichKEM
variable {P : Exchange} (K : AlekhnovichKEM P) {N : ℕ} {lam ρ : ℝ}

/-- The paper's `Γ₁`: how often the parties agree in a real execution, given the recipient's vectors and the noise. -/
def realAgreement (e : Fin P.ℓA → Str P.n) (Z : P.Table) : ℝ :=
  (P.senderErrors.cond (P.noise e · = Z)).ex fun f => (unif _).ex fun A => K.agreement ((e, Z), A, P.syndromes A f)

theorem realAgreement_le_one (e Z) : K.realAgreement e Z ≤ 1 :=
  Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one ..

theorem failure_eq :
    K.failure = P.recipientErrors.ex fun e => ((P.column e).iid (Fin P.ℓB)).ex fun Z => 1 - K.realAgreement e Z := by
  simp only [Law.ex_sub, Law.ex_const, ← P.map_noise, realAgreement, Law.ex_ex_cond, K.ex_agreement, sub_sub_cancel]

variable {K}

/-- **Lemma A.7.** Let every column of the noise have probability at least `ρ ≥ poly / 2^λ`. Then the recipient does almost as
well with random strings as with the real syndromes. -/
theorem Fits.realAgreement_le (fits : K.Fits N) (hard : BitSecure lam (Unpredictable (SD P.n P.kB P.tB)))
    (room : ((N : ℝ) ^ 138) ^ 2 ≤ ρ * 2 ^ lam) {e : Fin P.ℓA → Str P.n} {Z : P.Table}
    (likely : ∀ j, ρ ≤ (P.column e).mass (Z j)) : K.realAgreement e Z ≤ K.blindAgreement (e, Z) + 1 / 8 := by
  have large := fits.large
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have pos : 0 < ρ := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) room) (by positivity)
  have le : N ≤ N ^ 6 := Nat.le_self_pow (by omega) N
  have kB := fits.admissible.le_n.2.2.2.trans fits.length
  -- Given the noise, the sender's vectors are independent, each conditioned on its own column.
  let χ (j : Fin P.ℓB) := (fixedWeight P.n P.tB).cond fun f => (fun i => e i ⬝ᵥ f) = Z j
  have given : P.senderErrors.cond (P.noise e · = Z) = Law.pi χ :=
    (congrArg _ (funext fun f => propext funext_iff)).trans (Law.pi_cond (μ := fun _ => fixedWeight P.n P.tB)
      (E := fun j f => (fun i => e i ⬝ᵥ f) = Z j) fun j => pos.trans_le (likely j))
  have search (j) : Unpredictable (syndromeDecoding P.kB (χ j)) ((N ^ 6) ^ 23) (1 / ((N ^ 6 : ℕ) : ℝ) ^ 23) := by
    refine (decoding_hard_given (hard _ (Nat.pow_pos (by omega))) pos (likely j)).mono le_rfl ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ ρ]
    exact le_trans (le_of_eq (by push_cast; ring)) room
  have decision (j) := syndrome_pseudorandom_of_search (search j) (by omega) (kB.trans le) (fits.length.trans le)
  simp only [Pseudorandom, ← unif_prod_unif] at decision
  have all := indist_columns (ρ := χ) (f := fun (H : Matrix (Fin P.kB) (Fin P.n) F2) f => H *ᵥ f) (fun j => decision j)
    (fun f => (ringCirc_F2.mulVec (IsProj.id.hasCirc (s := 0)) ((IsProj.const f).hasCirc (s := 0))).mono
      (by simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 2 kB) fits.length)) fits.hybrid_size
  rw [← unif_fun, unif_prod_unif] at all
  have := fits.agreement_le (ρ := Law.pi χ) (z := fun _ => (e, Z)) (f := id) (ζ := .pure (e, Z))
    ((all.mono le_rfl fits.hybrid_loss).map_proj ((IsProj.const (e, Z)).prodMk .id))
  rw [realAgreement, given]
  exact this.trans (by rw [Law.ex_pure]; linarith)

end AlekhnovichKEM
end AlekhnovichSize
