import Deniable.Protocol
import Deniable.Statements

/-!
# The main theorem

The assumptions give the protocol of the paper, whose views depend only on what the parties claim. The two views in the
definition of bideniability have the same claims, and so have the three in that of off-the-record deniability.
-/

noncomputable section
namespace Deniable
open Complexity Cryptography

variable {ℓ : ℕ → ℕ} {P : ∀ n, Protocol (ℓ n)}

/-- Two views in which the parties make the same claims are indistinguishable. -/
theorem RevealsOnlyClaims.same_claims (h : RevealsOnlyClaims P) {m m' : ∀ n, Str (ℓ n)} {α β α' β' : ∀ n, Lie (ℓ n)}
    (alice : ∀ n, (α n).getD (m n) = (α' n).getD (m' n)) (bob : ∀ n, (β n).getD (m n) = (β' n).getD (m' n)) :
    Indistinguishable (fun n => (P n).view (m n) (α n) (β n)) fun n => (P n).view (m' n) (α' n) (β' n) := by
  obtain ⟨simulator, -, h⟩ := h
  have one (m : ∀ n, Str (ℓ n)) (α β : ∀ n, Lie (ℓ n)) : Indistinguishable (fun n => (P n).view (m n) (α n) (β n))
      fun n => (P n).setup.bind fun crs => (simulator n (crs, (α n).getD (m n), (β n).getD (m n))).map (crs, ·) := by
    have views := (h (fun _ => 1) (fun n _ _ => (m n, α n, β n)) (PTime.const 1).polyTime ⟨0, fun _ => (IsProj.const _).hasCirc⟩).map
      (f := fun _ p => (p.1, p.2 0)) (.of_isProj fun _ => by fun_prop)
    have single (n) (f : Str (P n).crs → Law (P n).Evidence) : ((P n).setup.bind fun crs => (f crs).map (crs, ·)) =
        (P n).setup.bind fun crs => (((f crs).iid (Fin 1)).map (· 0)).map (crs, ·) := by simp only [Law.iid, Law.pi_map_apply]
    exact ((Indistinguishable.of_eq fun n => single n _).trans views).trans (.of_eq fun n => (single n _).symm)
  exact (one m α β).trans (by simpa only [alice, bob] using (one m' α' β').symm)

theorem RevealsOnlyClaims.bideniable (h : RevealsOnlyClaims P) : Bideniable P :=
  fun _ _ => h.same_claims (fun _ => rfl) fun _ => rfl

theorem RevealsOnlyClaims.offTheRecord (h : RevealsOnlyClaims P) : OffTheRecord P :=
  fun _ _ _ => ⟨h.same_claims (fun _ => rfl) fun _ => rfl, h.same_claims (fun _ => rfl) fun _ => rfl⟩

/-- The protocol of the paper is fully deniable. -/
theorem Scheme.fullyDeniable {ℓ : Length} (P : Scheme ℓ) : FullyDeniable P.protocol :=
  ⟨P.correct, P.revealsOnlyClaims.bideniable, P.revealsOnlyClaims.offTheRecord⟩

theorem view_from_claims : ViewFromClaims := fun obfuscation oneWay ℓ time =>
  let ⟨P⟩ := Assumptions.scheme ⟨obfuscation, oneWay⟩ ⟨ℓ, time.ptime⟩
  ⟨P.protocol, P.efficient, P.fullyDeniable, P.revealsOnlyClaims⟩

/-- **Theorem 1.1.** -/
theorem fully_deniable_encryption : FullyDeniableEncryption := fun obfuscation oneWay ℓ time =>
  let ⟨P, efficient, deniable, _⟩ := view_from_claims obfuscation oneWay ℓ time
  ⟨P, efficient, deniable⟩

end Deniable
