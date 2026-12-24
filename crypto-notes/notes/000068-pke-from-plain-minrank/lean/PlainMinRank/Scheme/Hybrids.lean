import PlainMinRank.Attackers.Levels
import Shared.Cryptography.Ensembles

/-!
# Hybrid arguments with reductions that are not affine

The security proof of the scheme solves linear equations, so it cannot use the affine tests of the rest of the proof. These are
the usual rules for circuits of polynomial size, for each kind of attacker and each level of hardness.
-/

noncomputable section
namespace PlainMinRank.Scheme
open Complexity Cryptography Filter Shared

variable {X C Y : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (C n)] [∀ n, Finite (C n)] [∀ n, Nonempty (C n)] [∀ n, Bits (Y n)]

/-- The two sequences of laws cannot be told apart. A problem is `Hard` if this holds with the uniform laws on the right. -/
def Alike (𝒞 : Circuits) (level : Growth) (μ ν : ∀ n, Law (X n)) : Prop := level.holds fun n => 𝒞.Indist (μ n) (ν n)

namespace Alike
variable {𝒞 : Circuits} {level : Growth} {μ ν ρ μ' ν' : ∀ n, Law (X n)}

theorem monotone : Monotonic fun n => 𝒞.Indist (μ n) (ν n) := fun _ _ _ _ _ h => Circuits.Indist.mono h

theorem congr (h : Alike 𝒞 level μ ν) (left : ∀ n, μ n = μ' n) (right : ∀ n, ν n = ν' n) : Alike 𝒞 level μ' ν' :=
  funext left ▸ funext right ▸ h

theorem symm (h : Alike 𝒞 level μ ν) : Alike 𝒞 level ν μ :=
  Level.imp (L := level.holds) h monotone (.of_forall fun _ _ _ h => Circuits.Indist.symm h)

theorem trans (h : Alike 𝒞 level μ ν) (h' : Alike 𝒞 level ν ρ) : Alike 𝒞 level μ ρ :=
  Level.of_reduces (L := level.holds) (Level.and (L := level.holds) h h' monotone monotone) <|
    .linear (monotone.and monotone) monotone (.const 1) (.const 0) (.const 2) <|
      .of_forall fun _ _ _ _ h => (Circuits.Indist.trans h.1 h.2).mono (by omega) (by push_cast; linarith)

theorem of_close {δ : ℕ → ℝ} (close : ∀ n, Close (δ n) (μ n) (ν n)) (small : ∀ᶠ n in atTop, δ n ≤ 1 / 2 ^ n) :
    Alike 𝒞 level μ ν :=
  Level.imp (L := level.holds) (Level.of_le_inv_two_pow small) (monotonic_le δ) <|
    .of_forall fun n _ _ le => (Circuits.Indist.of_close (close n)).mono le_rfl le

/-- The rule (Post-processing), for circuits of polynomial size with uniform coins. -/
theorem process (h : Alike 𝒞 level μ ν) (g : ∀ n, X n → C n → Y n) (small : PolySize fun n (p : X n × C n) => g n p.1 p.2)
    (short : PolyBounded fun n => len (Y n)) :
    Alike 𝒞 level (fun n => (μ n).bind fun x => law (g n x)) fun n => (ν n).bind fun x => law (g n x) := by
  obtain ⟨s, hs, circuit⟩ := small
  refine Level.of_reduces (L := level.holds) h <| .linear monotone monotone (.const 1)
    (((PolyBounded.const 9).mul hs).add ((PolyBounded.const 4).mul short)) (.const 1) <| .of_forall fun n S ε _ h => ?_
  rw [Nat.cast_one, one_mul]
  exact (Circuits.Indist.bind (unif (C n)) fun coins => Circuits.Indist.map h (f := fun x => g n x coins)
    ((circuit n).comp_proj (f := fun x => (x, coins)) (by fun_prop)) (by omega)).congr (by same_law) (by same_law)

end Alike
end PlainMinRank.Scheme
