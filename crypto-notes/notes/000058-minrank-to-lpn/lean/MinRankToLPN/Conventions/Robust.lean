import MinRankToLPN.Conventions
import Shared.Complexity.Bits.Degree

/-!
# The reductions that are not affine

Almost every hybrid step is an affine function of its challenge, and runs the attacker once. There are two exceptions. Iterating a
quadratic generator has a constant degree above one, and conditioning on a likely event runs the attacker twice.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank

/-- Run an attacker of `𝒟`, or run two of them and accept if both do. -/
def twice (𝒟 : Tests) : Tests where
  attackers := 𝒟.attackers ∪
    {T | ∃ D ∈ 𝒟.attackers, ∃ D' ∈ 𝒟.attackers, T = fun x => D (fun n => x (2 * n)) * D' fun n => x (2 * n + 1)}
  nonempty := 𝒟.nonempty.mono Set.subset_union_left
  bounded := by
    rintro T (h | ⟨D, h, D', h', rfl⟩) x
    · exact 𝒟.bounded T h x
    · exact ⟨mul_nonneg (𝒟.bounded D h _).1 (𝒟.bounded D' h' _).1,
        (mul_le_of_le_one_left (𝒟.bounded D' h' _).1 (𝒟.bounded D h _).2).trans (𝒟.bounded D' h' _).2⟩

/-- Apply a polynomial map of degree at most `d`, and then an attacker of `𝒟`. -/
def afterDegree (d : ℕ) (𝒟 : Tests) : Tests where
  attackers := {T | ∃ D ∈ 𝒟.attackers, ∃ (k : ℕ) (f : Str k → ℕ → F2), DegLE f d ∧ T = fun x => D (f fun i => x i)}
  nonempty := 𝒟.nonempty.elim fun D h => ⟨_, D, h, 0, fun _ => 0, DegLE.const 0, rfl⟩
  bounded := by
    rintro _ ⟨D, h, k, f, -, rfl⟩ x
    exact 𝒟.bounded D h _

/-- What holds in this regime also holds against attackers that begin with a map of constant degree. -/
class Robust (l : Filter Scale) : Prop where
  afterDegree (d : ℕ) {P : Scale → Prop} : (∀ᶠ s in l, P s) → ∀ᶠ s in l, P ⟨afterDegree d s.tests, s.q, s.ε⟩

/-- The regime `l'` allows the square root of the advantage that `l` allows. So what holds in `l` holds in `l'`, even against two runs
of the attacker and with the square of the advantage. -/
structure SquareRoot (l l' : Filter Scale) : Prop where
  once {P : Scale → Prop} : (∀ᶠ s in l, P s) → ∀ᶠ s in l', P s
  twice {P : Scale → Prop} : (∀ᶠ s in l, P s) → ∀ᶠ s in l', P ⟨twice s.tests, s.q, s.ε ^ 2⟩

end MinRankToLPN
