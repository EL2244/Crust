import MerklePuzzles.Definitions.Security
import Shared.Complexity.WordRAM.Random
import Shared.Cryptography.Monotonic

/-!
# Consequences of the definition of security

Security survives a stronger assumption and a weaker attacker. For programs, it has the two readings that follow
Definition 8.3 in the paper.
-/

namespace MerklePuzzles
open Filter

theorem InSize.of_le {X Y : Type} [Written X] [Written Y] {A : X → Law Y} {S S' : ℝ} (h : InSize A S) (le : S ≤ S') :
    InSize A S' := h.imp fun _ h => ⟨h.1.mono (Nat.floor_le_floor le), h.2⟩

variable {n : ℕ → ℕ} {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {S S' T T' ε : ℕ → ℝ}

theorem InTime.of_le {A : ∀ N, X N → Law (Y N)} (h : InTime n A T) (le : ∀ᶠ N in atTop, T N ≤ T' N) : InTime n A T' :=
  h.imp fun _ h => by filter_upwards [h, le] with N h le x using (h x).mono (Nat.floor_le_floor le)

namespace SecureUnder
variable {P : ℕ → Problem} {success : ∀ N, (X N → Law (Y N)) → ℝ} (h : SecureUnder n P T success S ε)
include h

/-- If every fast program fails at all large lengths, then so does every attacker. -/
theorem at_all_large_lengths (hard : ∀ A, InTime n A T → ∀ᶠ N in atTop, ¬ (P N).SolvedBy (A N))
    (attacker : ∀ N, X N → Law (Y N)) (fast : InTime n attacker S) : ∀ᶠ N in atTop, success N (attacker N) < ε N := by
  obtain ⟨A, fast, solves⟩ := h.programs attacker fast
  filter_upwards [hard A fast, solves] with N fails solves using not_le.1 (mt solves fails)

/-- If every fast program fails at infinitely many lengths, then so does every attacker. -/
theorem infinitely_often (hard : ∀ A, InTime n A T → ∃ᶠ N in atTop, ¬ (P N).SolvedBy (A N))
    (attacker : ∀ N, X N → Law (Y N)) (fast : InTime n attacker S) : ∃ᶠ N in atTop, success N (attacker N) < ε N := by
  obtain ⟨A, fast, solves⟩ := h.programs attacker fast
  exact ((hard A fast).and_eventually solves).mono fun N both => not_le.1 (mt both.2 both.1)

/-- Security survives a stronger assumption and a weaker attacker. -/
theorem weaken (harder : ∀ᶠ N in atTop, T N ≤ T' N) (weaker : ∀ᶠ N in atTop, S' N ≤ S N) :
    SecureUnder n P T' success S' ε where
  circuits := by
    filter_upwards [h.circuits, harder, weaker] with N secure harder weaker hard attacker small
    exact secure (fun ⟨A, small, solves⟩ => hard ⟨A, small.of_le harder, solves⟩) attacker (small.of_le weaker)
  programs attacker fast := (h.programs attacker (fast.of_le weaker)).imp fun _ h => ⟨h.1.of_le harder, h.2⟩

end SecureUnder

/-! ## The same in terms of the exponents -/

variable {problems problems' : Set (ℕ → Problem)} {τ τ' E E' μ : ℝ} (large : ∀ N, N ≤ n N)
include large

private theorem one_le_scale : ∀ᶠ N in atTop, (1 : ℝ) ≤ n N :=
  (eventually_ge_atTop 1).mono fun N le => Nat.one_le_cast.2 (le.trans (large N))

theorem SecureUnder.weaken_exponents {P : ℕ → Problem} {success : ∀ N, (X N → Law (Y N)) → ℝ}
    (h : SecureUnder n P (n · ^ τ) success (fun N => ((n N : ℝ) ^ μ) ^ E) ε) (pos : 0 < μ) (harder : τ ≤ τ')
    (weaker : E' ≤ E) : SecureUnder n P (n · ^ τ') success (fun N => ((n N : ℝ) ^ μ) ^ E') ε :=
  h.weaken ((one_le_scale large).mono fun _ one => Real.rpow_le_rpow_of_exponent_le one harder)
    ((one_le_scale large).mono fun _ one => Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow one pos.le) weaker)

theorem HasGap.weaken {Z : ℕ → Type} [∀ N, Written (Z N)] {protocol : ∀ N, Protocol (X N) (Y N) (Z N)}
    (h : HasGap n protocol problems τ μ E) (pos : 0 < μ) (fewer : problems' ⊆ problems) (harder : τ ≤ τ')
    (weaker : E' ≤ E) : HasGap n protocol problems' τ' μ E' :=
  let ⟨works, x, hx, secure⟩ := h
  ⟨works, x, hx, fun P mem => (secure P (fewer mem)).weaken_exponents large pos harder weaker⟩

theorem GivesKeyExchange.weaken (h : GivesKeyExchange n problems τ E) (fewer : problems' ⊆ problems) (harder : τ ≤ τ')
    (weaker : E' ≤ E) : GivesKeyExchange n problems' τ' E' :=
  let ⟨l, protocol, μ, pos, gap⟩ := h
  ⟨l, protocol, μ, pos, gap.weaken large pos fewer harder weaker⟩

theorem GivesOneWayFunction.weaken (h : GivesOneWayFunction n problems τ E) (fewer : problems' ⊆ problems)
    (harder : τ ≤ τ') (weaker : E' ≤ E) : GivesOneWayFunction n problems' τ' E' :=
  let ⟨μ, pos, x, hx, a, b, f, draw, evaluate, secure⟩ := h
  ⟨μ, pos, x, hx, a, b, f, draw, evaluate, fun P mem => (secure P (fewer mem)).weaken_exponents large pos harder weaker⟩

end MerklePuzzles
