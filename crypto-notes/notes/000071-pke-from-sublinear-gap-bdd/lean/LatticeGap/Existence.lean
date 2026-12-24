import LatticeGap.Security
import LatticeGap.Scheme.Correct
/-!
# Public-key encryption from worst-case decoding

We run the scheme with `ℓ = n` and fair coins at the precision `2 ^ (-n)`. That changes neither its correctness nor
its security by more than a negligible amount.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter

section
variable {PK SK M C : Type} {E E' : Encryption PK SK M C} {ε δ : ℝ}

theorem Implements.close_view (h : Implements ε E' E) (m : PK → M) : Close (ε + ε) (E'.view m) (E.view m) :=
  h.gen.bind_bind fun _ => (h.enc _ _).map _

theorem Implements.correct (h : Implements ε E' E) (correct : E.Correct δ) : E'.Correct (δ + (ε + ε)) := fun m => by
  have := (h.gen.bind_bind fun keys => (h.enc keys.1 m).map (E.dec keys.2)).pr_le (· ≠ some m)
  simp only [Encryption.error, h.dec]
  exact this.trans (add_le_add (correct m) le_rfl)

end

/-- The scheme can be run by Turing machines with fair coins. -/
theorem exists_implementation (P : PrimeChoice) :
    ∃ E : ∀ n, Encryption (PublicKey n n) (SecretKey n n) F2 (Ciphertext n n),
    Encryption.IsEfficient E ∧ ∀ n, Implements (1 / 2 ^ n) (E n) (scheme P n n) := by
  obtain ⟨⟨gen, hgen, closeGen⟩, ⟨encrypt, henc, closeEnc⟩, hdec⟩ := scheme_is_efficient P
  refine ⟨fun n => ⟨gen ((n, n), n), fun key m => encrypt (⟨(n, n), key, m⟩, n), (scheme P n n).dec⟩, ⟨?_, ?_, ?_⟩,
    fun n => ⟨closeGen (n, n) n, fun key m => closeEnc ⟨(n, n), key, m⟩ n, rfl⟩⟩
  · exact samplable_iff.2 (hgen.call (n := fun n : ℕ => ((n, n), n)) (by ptime))
  · exact ppt_iff.2 (henc.call (n := fun p : Σ n, PublicKey n n × F2 => (⟨(p.1, p.1), p.2⟩, p.1)) (by ptime))
  · exact efficient_iff.2 (hdec.call (n := fun p : Σ n, SecretKey n n × Ciphertext n n => (p.1, p.1)) (by ptime) .var)

/-- **Public-key encryption from worst-case lattice decoding with a sublinear gap.** -/
theorem encryption_from_decoding : EncryptionFromDecoding := fun hard P => by
  obtain ⟨E, efficient, implements⟩ := exists_implementation P
  have precise := Negligible.inv_two_pow.add .inv_two_pow
  refine ⟨E, implements, efficient, ?_, fun D hD => ?_⟩
  · let error (n : ℕ) (m : F2) := (E n).gen.ex fun keys => (E n).error keys m
    have exponential : Negligible fun n => Real.exp (-n / 8) :=
      negligible_def.2 fun c => by simp only [Real.abs_exp]; growth
    refine ⟨fun n => max (error n 0) (error n 1),
      (exponential.add precise).of_le (scheme_is_correct.mono fun n h => ?_), fun n m => ?_⟩
    · have correct := (implements n).correct (h P n)
      have nonneg : 0 ≤ error n 0 := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
      rw [abs_of_nonneg (le_max_of_le_left nonneg)]
      exact max_le (correct 0) (correct 1)
    · obtain rfl | rfl : m = 0 ∨ m = 1 := by revert m; decide
      exacts [le_max_left _ _, le_max_right _ _]
  · refine (((secure_unless_easy P).resolve_right hard D hD).add (precise.add precise)).of_le (.of_forall fun n => ?_)
    rw [← two_mul]
    exact (abs_abs _).trans_le (advantage_le_of_replace (D n) (H := fun μ => (E n).view fun _ => μ) (H' := view P n n)
      fun μ => advantage_le_of_close _ ((implements n).close_view _))

end LatticeGap
