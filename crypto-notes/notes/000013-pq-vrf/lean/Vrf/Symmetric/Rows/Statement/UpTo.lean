import Vrf.Symmetric.Statement.AsconAnyKey
import Vrf.Symmetric.Statement.Secrecy
import Vrf.Core.Statement.Reductions
import Vrf.Qrom.Statement.Normal
/-! # Uniqueness and unbiasability, up to the binding of the key (designs/d-symmetric/proofs.md, section 6)

Where a fixed cipher binds the key, no bound holds for all owners. The chance of naming a key with two openings stays a term, for a
named owner that holds H′ and makes the other calls of the given one. -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Qrom
variable {G Z W P K Y : Type} {RG : G → Type} {V : Z → Type}

structure UpTo (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (E : Env (G ⊕ Z) (Two RG V)) (μ : PMF Y)
    (b : Effort → ℕ → ℝ) : Prop where
  wrong : ∀ (e : Effort) m A, e.Fits all (A ()) → Short m A → (F.scheme Γ Y).toVerifier.wrong (beside E (.random fun _ => μ))
    (F.truth.hashed Y) A ≤ b e m + F.ambiguous Γ E ((Normal.holding (S := (F.core Γ).toVerifier) μ id).run A)
  forks : ∀ (e : Effort) A, e.Fits all (A ()) → (F.scheme Γ Y).toVerifier.forks (beside E (.random fun _ => μ)) A ≤
    b e 2 + F.ambiguous Γ E ((Normal.holding (S := (F.core Γ).toVerifier) μ id).run ((F.scheme Γ Y).toVerifier.pair.run A))
  hits : ∀ (e : Effort) target A (p : ℝ), e.Fits all (A ()) → 0 ≤ p → (∀ k x, mass μ (target k x) ≤ p) →
    (F.scheme Γ Y).toVerifier.hits (beside E (.random fun _ => μ)) target A ≤ e.work 1 * p
  steers : ∀ (e : Effort) m N χ want (A : (F.scheme Γ Y).toVerifier.Owner m N) (ε : ℝ), e.Fits Sum.isLeft (A ()) → 0 ≤ ε →
    (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ ε) → let S := (F.scheme Γ Y).toVerifier; let E' := beside E (.random fun _ => μ)
    S.steers E' χ want A ≤ S.allowed E' χ want A μ + b e m + F.ambiguous Γ E ((Normal.toClaims (S := (F.core Γ).toVerifier) μ χ).run A) + √(e.work 0 * ε)
/-- **From values to outputs.** -/
def FromValues : Prop := ∀ (G Z W P K Y : Type) (RG : G → Type) (V : Z → Type) (F : Frame RG V W K) rel (Γ : Nizk.System rel V P K) E
  (μ : PMF Y) b, Quantum.Tabled E all → (∀ (e : Effort) m B, e.Fits all (B ()) → Short m B →
    (F.core Γ).wrong E F.truth B ≤ b e m + F.ambiguous Γ E B) → UpTo F Γ E μ b
end Vrf.Symmetric.Rows
