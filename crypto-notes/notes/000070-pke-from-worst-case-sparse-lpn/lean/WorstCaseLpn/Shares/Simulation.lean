import WorstCaseLpn.Shares.Split
import Shared.Cryptography.Definitions.Attackers

/-! # Real or made up? (Section 2 and Lemma 7.4)

The reduction knows the value `val o` of every wire, and has noisy equations for a secret `ξ` that it does not know. It picks
uniform vectors `Ψ o`, and the *shares* are `Φ o = Ψ o + val o • ξ`. It can then publish a noisy equation for the share of any sum
of wires:

* If the sum has the value 0, then `ξ` cancels, and the equation is made up.
* If it has the value 1, then a real right side supplies the missing term.

If no real equation is used more than `r` times, then by Lemma 7.2 all the published equations can have independent noise of bias
`β / r`. So nobody can tell which is which, even given all the shares. -/

noncomputable section
namespace WorstCaseLpn.Shares
open Complexity Cryptography Finset Matrix

variable {W J T : Type} [Fintype W] {N r : ℕ} {β : ℝ}

/-- The share of a sum of wires is the sum of their shares. -/
def share (Φ : W → Str N) (sum : W → F2) : Str N := sum ᵥ* .of Φ

/-- The shares of the values `val` under the secret `ξ`. -/
def sharesOf (Ψ : W → Str N) (val : W → F2) (ξ : Str N) : W → Str N := Ψ + fun o => val o • ξ

theorem share_sharesOf (Ψ : W → Str N) (val sum : W → F2) (ξ : Str N) :
    share (sharesOf Ψ val ξ) sum = share Ψ sum + (sum ⬝ᵥ val) • ξ := by
  funext i
  simp [share, sharesOf, vecMul, dotProduct, mul_add, sum_add_distrib, sum_mul, mul_assoc]

variable (source : T → J) (sum : T → W → F2) (val : W → F2) (left : J → Str N)

/-- The true right sides of the published equations. Equation `t` applies the given left side `source t` to the share of
`sum t`. -/
def published (Φ : W → Str N) : T → F2 := fun t => left (source t) ⬝ᵥ share Φ (sum t)

/-- What the reduction computes in their place, from the given right sides `y` and its coins `(Ψ, f)`. -/
def imitation (y : J → F2) (coins : (W → Str N) × (T → F2)) : T → F2 :=
  fun t => published source sum left coins.1 t + y (source t) * (sum t ⬝ᵥ val) + coins.2 t

/-- **Lemma 7.4.** The shares are uniform, and the imitation is their equations with independent noise of bias `β / r`. So their
joint law depends neither on the values of the wires nor on the secret. -/
theorem simulation [Fintype J] [DecidableEq J] [Fintype T] (β0 : 0 < β) (β1 : β ≤ 1) (r0 : 0 < r)
    (few : ∀ j, #{t | source t = j ∧ sum t ⬝ᵥ val ≠ 0} ≤ r) :
    ∃ coins : Law ((W → Str N) × (T → F2)), ∀ (left : J → Str N) (ξ : Str N),
      (coins.bind fun ω => (noise J β).map fun e =>
        (sharesOf ω.1 val ξ, imitation source sum val left (fun j => left j ⬝ᵥ ξ + e j) ω)) =
      (unif (W → Str N)).bind fun Φ => (noise T (β / r)).map fun ν => (Φ, published source sum left Φ + ν) := by
  obtain ⟨F, split⟩ := split_noise β0 β1 r0 few
  refine ⟨(unif _).prod F, fun left ξ => ?_⟩
  have uniform : (law fun Ψ : W → Str N => sharesOf Ψ val ξ) = unif _ := law_add_right _
  have correct (Ψ : W → Str N) (f : T → F2) (e : J → F2) : imitation source sum val left (fun j => left j ⬝ᵥ ξ + e j) (Ψ, f) =
      published source sum left (sharesOf Ψ val ξ) + fun t => e (source t) * (sum t ⬝ᵥ val) + f t := by
    funext t
    simp only [imitation, published, Pi.add_apply, share_sharesOf, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  conv_rhs => rw [← uniform, ← split]
  simp only [Law.prod_bind, correct, law_bind, Law.bind_map, Law.map_map]

end WorstCaseLpn.Shares
