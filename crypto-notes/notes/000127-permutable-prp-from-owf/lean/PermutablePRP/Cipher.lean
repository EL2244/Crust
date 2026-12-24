import PermutablePRP.Cipher.Hiding
import PermutablePRP.Cipher.Pseudorandom

/-!
# The permutable PRP (Section 8)

`Cipher/Construction` defines the cipher from a sampler and a generator. Its permuted keys compute what they should
(`Correctness`), its algorithms are efficient (`Efficiency`, `Algorithms`), it hides `Γ` (`Hiding`), and it is a strong PRP
(`Pseudorandom`). It remains to pass from the concrete loss of `Hiding` to polynomial or subexponential security.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Finset

/-- A smaller attacker has fewer domains to choose from. -/
theorem monotonic_domains {P : ℕ → ℕ → ℕ → ℝ → Prop} (h : ∀ N, Monotonic fun lam => P lam N) :
    Monotonic fun lam S ε => ∀ N ≤ 2 ^ S, P lam N S ε :=
  fun _ _ _ _ _ secure hS hε N hN => h N (secure N (hN.trans (Nat.pow_le_pow_right two_pos hS))) hS hε

/-- The cipher is permutable, at both ends, against any class of tests that the generator fools. -/
theorem Sampler.permutable (sampler : Sampler) {C : Tests} {L : Level} [L.IsStandard] {G : ∀ lam, Str lam → Str lam × Str lam}
    (hG : Efficient G) (secure : L fun lam => C.FooledBy (G lam)) (e : ℕ) :
    L fun lam S ε => ∀ N ≤ 2 ^ S, ∀ side Γ, #Γ.support ≤ S →
      C.Indist S ε ((sampler.cipher (G lam) e N).permutedKey side Γ false)
        ((sampler.cipher (G lam) e N).permutedKey side Γ true) := by
  obtain ⟨d, hides⟩ := sampler.hides C hG e
  have tiny : L fun lam _ ε => 1 / 2 ^ lam ≤ ε := Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)
  refine Level.of_reduces (Level.and secure tiny (by monotonic) (by monotonic)) <|
    .of_polynomial_loss (fun lam S => S + (lam + S + S + 2) ^ d) (fun lam S => (lam + S + S + 2) ^ d + 2)
      (.of_forall fun lam S ε pos ⟨fooled, tiny⟩ N hN side Γ few => ?_) (by ptime) (by monotonic)
      (monotonic_domains fun _ => by monotonic)
  have short := width_le hN
  refine (hides lam N side Γ S _ ε pos.le (Nat.pow_le_pow_left (by omega) d) fooled).mono le_rfl ?_
  rw [Nat.cast_add _ 2, add_mul, ← mul_one_div, Nat.cast_ofNat]
  linarith

end PermutablePRP
