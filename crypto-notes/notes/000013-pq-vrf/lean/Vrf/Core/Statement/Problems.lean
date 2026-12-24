import Common.Seeded
import Vrf.Core.Statement.Work
/-! # The hard problems

Each definition is the advantage of one named program, as in note 000001 (`Common.Hardness`): no time is counted, so a term has
content only at a written reduction. Instances are classical, and solvers may be shadows. Decision advantages carry a sign.
Collisions, PRFs and generators are `Common.collision`, `Common.prf` and `Common.prg`. -/
noncomputable section
namespace Vrf.Core
open Classical Common Matrix
variable {Q T K X : Type} {R : Q → Type} (E : Env Q R) {k m n : ℕ}

section Lattices
variable {A : Type} [CommRing A] [Fintype A]
/-- Module-LWE over the ring `A`, such as `Z_q[X]/(X^n + 1)`, with `m` samples, rank `k`, secret `χ` and noise `ψ`, of which `π` shows a
part (all, or some coefficients of some samples): tell `π (M s + e)` from `π` of a uniform vector, for a uniform `M`. -/
def mlweShown (χ : PMF (Fin k → A)) (ψ : PMF (Fin m → A)) (π : (Fin m → A) → T)
    (D : Matrix (Fin m) (Fin k) A × T → Prog Q R Prop) : ℝ :=
  tell E (sample do let M ← unif (Matrix (Fin m) (Fin k) A); let s ← χ; let e ← ψ; pure (M, π (M *ᵥ s + e)))
    (sample do let M ← unif (Matrix (Fin m) (Fin k) A); let u ← unif (Fin m → A); pure (M, π u)) D
/-- Module-LWE with whole samples. Plain LWE is the case `A = ZMod q`. -/
abbrev mlwe (χ : PMF (Fin k → A)) (ψ : PMF (Fin m → A)) := mlweShown E χ ψ id
/-- Module-SIS for `(M | -I)` with a uniform `M`: find `x ≠ 0` such that `x` and `M x` are short. The
homogeneous form asks `M x = 0` in `short`. -/
def msis (short : (Fin k → A) → (Fin m → A) → Prop) (B : Matrix (Fin m) (Fin k) A → Prog Q R (Fin k → A)) : ℝ := E.Pr do
  let M ← sample (unif (Matrix (Fin m) (Fin k) A)); let x ← B M
  pure (x ≠ 0 ∧ short x (M *ᵥ x))
end Lattices

/-- A pseudorandom permutation, called forward only: tell `F k` under a uniform key from a uniform permutation. -/
def prp [Fintype K] [Nonempty K] [Fintype X] (F : K → X → Prog Q R X) (D : Prog (Q ⊕ X) (Two R fun _ => X) Prop) : ℝ :=
  E.Pr (do let k ← sample (unif K); D.via fun | .inl y => call y | .inr x => F k x) -
  E.Pr (do let π ← sample (unif (Equiv.Perm X)); D.via fun | .inl y => call y | .inr x => pure (π x))
/-- One-wayness of `f a` on the distribution `χ`, for a public `a`. The check runs `f` again, so `f` should not draw. -/
def oneWay {A S : Type} (pub : Prog Q R A) (f : A → S → Prog Q R T) (χ : PMF S) (B : A → T → Prog Q R S) : ℝ := E.Pr do
  let a ← pub; let t ← f a (← sample χ); let s' ← B a t
  pure ((← f a s') = t)
end Vrf.Core
