import OneWayHelp.Definitions.Helper

/-!
# One-way functions can help key agreement: the statements

Throughout, `ε` is the probability with which the parties of a key agreement have to agree, and `s` is ordinary or
infinitely-often security. The helper itself always has ordinary security.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

/-- **Theorem 5.1, first sentence.** The helper is falsifiable. It also has an efficient (if insecure) implementation,
as every primitive must. -/
def HelperIsFalsifiablePrimitive : Prop := helper.Falsifiable ∧ ∃ Z, helper.Implements Z ∧ PolyTime (ask Z)

/-- The helper does not contradict one-way functions: relative to some oracle, both are secure. -/
def BothCanBeSecure : Prop :=
  ∃ x, ((OWF .ordinary).joint helper).Implements x ∧ ((OWF .ordinary).joint helper).SecureRelativeTo x x

/-- **Theorem 5.1(a).** A one-way function and the helper together give key agreement in three messages. The reduction
is parameter-aware fully black-box, and it is also semi-black-box. -/
def TogetherTheyGiveKeyAgreement : Prop :=
  ∃ C : (∀ ℓ, Str ℓ → Str ℓ) × (∀ κ, Helper κ) → ℕ → Exchange, (∀ x ℓ, (C x ℓ).messages = 3) ∧
    ∀ ε s, AgreementInRange ε →
      IsConstruction (KA ε s) ((OWF s).joint helper) C ∧
      HasSingleBlackBoxProof (KA ε s) ((OWF s).joint helper) C ∧
      ∀ x, ((OWF s).joint helper).Implements x → PreservesSecurityOf (KA ε s) ((OWF s).joint helper) C x

/-- **Theorem 5.1(b).** By a fully black-box reduction, even a parameter-aware one, the helper alone gives neither a
one-way function nor key agreement, not even with infinitely-often security. -/
def NoFullyBlackBoxReduction : Prop :=
  ∀ s, ¬ParameterAwareFullyBlackBox (OWF s) helper ∧
    ∀ ε, AgreementInRange ε → ¬ParameterAwareFullyBlackBox (KA ε s) helper

/-- **Theorem 5.1(c).** With ordinary security, it gives neither by a ∀∃-semi-black-box reduction. -/
def NoSemiBlackBoxReduction : Prop :=
  ¬ForallExistsSemiBlackBox (OWF .ordinary) helper ∧
    ∀ ε, AgreementInRange ε → ¬ForallExistsSemiBlackBox (KA ε .ordinary) helper

/-- **Proposition 13.2.** Relative to one oracle, the helper is secure and there are no one-way functions and no key
agreement with ordinary security. -/
def SeparatingOracle : Prop :=
  ∃ Z, helper.Implements Z ∧ helper.SecureRelativeTo Z Z ∧
    (∀ C : helper.Candidate → (OWF .ordinary).Candidate, BlackBox C → ¬(OWF .ordinary).SecureRelativeTo Z (C Z)) ∧
    ∀ ε, AgreementInRange ε → ∀ C : helper.Candidate → (KA ε .ordinary).Candidate, BlackBox C →
      (KA ε .ordinary).Implements (C Z) → ¬(KA ε .ordinary).SecureRelativeTo Z (C Z)

/-- **Corollary 7.6.** The conjecture of Couteau, Farshim and Mahmoody fails in the following forms, in the presence of
any class of primitives that contains the helper, such as the falsifiable ones. Nothing is claimed about fully black-box
reductions with one time bound for all adversaries. -/
def OneWayFunctionsAreNotUseless : Prop :=
  ∀ ε, AgreementInRange ε → ∀ 𝒵 : Set Primitive, helper ∈ 𝒵 →
    (∀ X ∈ [ParameterAwareFullyBlackBox, SemiBlackBox, ForallExistsSemiBlackBox],
      ∀ Y ∈ [ParameterAwareFullyBlackBox, SemiBlackBox, ForallExistsSemiBlackBox],
        ¬Useless X Y (OWF .ordinary) (KA ε .ordinary) 𝒵) ∧
    ¬Useless ParameterAwareFullyBlackBox ParameterAwareFullyBlackBox (OWF .infinitelyOften) (KA ε .infinitelyOften) 𝒵

/-- **Proposition 14.1.** Part (c) does not extend to infinitely-often security: by a semi-black-box reduction, the
helper alone does give infinitely-often one-way functions and key agreement. -/
def HelperSufficesInfinitelyOften : Prop :=
  SemiBlackBox (OWF .infinitelyOften) helper ∧ ∀ ε, AgreementInRange ε → SemiBlackBox (KA ε .infinitelyOften) helper

end OneWayHelp
