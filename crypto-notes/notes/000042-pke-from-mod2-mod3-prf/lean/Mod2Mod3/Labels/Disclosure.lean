import Mod2Mod3.Labels.FromExamples
import Shared.Probability.Distance

/-! # One bit of a label

A label must be computable by the key holder if the hidden bit selects it, and uniform to her if not. And it must be made
from examples, with no knowledge of the hidden bit or of the key. -/

namespace Mod2Mod3
open Complexity Cryptography

variable {K X Y : Type} [Bits X] [Finite X] [Nonempty X] [Bits Y]

/-- A way to make a public string and a secret bit from examples for an unknown key k. If k has the property P, then anyone
who can evaluate `F k` recovers the secret from the public string. If not, then the secret is uniform given the public
string. Both hold up to the error η, and T bounds all costs. -/
structure Disclosure (F : K → X → Y) (P : K → Prop) (T : ℕ) (η : ℝ) : Type 1 where
  (Coins Public : Type)
  [finiteCoins : Finite Coins] [nonemptyCoins : Nonempty Coins] [bitsPublic : Bits Public] [finitePublic : Finite Public]
  pub : K → Coins → Public
  secret : K → Coins → F2
  recover : (X → Y) → Public → F2
  reveals : ∀ k, P k → ((unif Coins).pr fun ω => recover (F k) (pub k ω) ≠ secret k ω) ≤ η
  hides : ∀ k, ¬P k → Close η (law fun ω => (pub k ω, secret k ω)) (law fun ω : Coins × F2 => (pub k ω.1, ω.2))
  fromExamples : FromExamples F (fun k ω => (pub k ω, secret k ω)) T
  short : len Public ≤ T
  /-- Recovery is cheap, given any circuit R that evaluates the function from some description w of it. -/
  cheap : ∀ {W : Type} [Bits W] {R : W × X → Y} {S : ℕ}, HasCirc R S →
    HasCirc (fun p : W × Public => recover (fun x => R (p.1, x)) p.2) (T * (S + 1))

attribute [instance] Disclosure.finiteCoins Disclosure.nonemptyCoins Disclosure.bitsPublic Disclosure.finitePublic

/-- Both cases at once: the secret is close to the recovered bit if P holds, and to a uniform bit otherwise. -/
theorem Disclosure.close {F : K → X → Y} {P : K → Prop} {T : ℕ} {η : ℝ} (D : Disclosure F P T η) (k : K)
    [Decidable (P k)] :
    Close η (law fun ω => (D.pub k ω, D.secret k ω))
      (law fun ω : D.Coins × F2 => (D.pub k ω.1, if P k then D.recover (F k) (D.pub k ω.1) else ω.2)) := by
  by_cases h : P k
  · simp only [ite_eq_left h]
    rw [law_fst fun ω => (D.pub k ω, D.recover (F k) (D.pub k ω))]
    exact (close_map_map (unif D.Coins) _ _).symm.mono (by simpa using D.reveals k h)
  · simp only [ite_eq_right h]
    exact D.hides k h

end Mod2Mod3
