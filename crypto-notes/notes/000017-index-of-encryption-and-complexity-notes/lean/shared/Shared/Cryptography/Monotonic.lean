import Shared.Cryptography.Definitions
import Shared.Cryptography.Ensembles

/-! # Every notion of security gets weaker when the size falls or the advantage grows -/

noncomputable section
namespace Cryptography
open Complexity

variable {S S' : ℕ} {ε ε' : ℝ} {K K' X Y Q R PK SK M C A B : Type}

theorem HasOracleCirc.weaken [Bits Q] [Bits R] [Bits X] [Bits Y] {A : (Q → R) → X → Y} (h : HasOracleCirc A S')
    (hS : S' ≤ S) : HasOracleCirc A S := h.imp fun _ h => ⟨h.1.trans hS, h.2⟩

theorem HasRandomCirc.mono [Bits X] [Bits Y] {f : X → Law Y} (h : HasRandomCirc f S') (hS : S' ≤ S) : HasRandomCirc f S :=
  h.imp fun _ ⟨le, g, circ, eq⟩ => ⟨le.trans hS, g, circ.mono hS, eq⟩

theorem OracleIndist.mono [Bits Q] [Bits R] {μ ν : Law (Q → R)} (h : OracleIndist S ε μ ν) (hS : S' ≤ S) (hε : ε ≤ ε') :
    OracleIndist S' ε' μ ν := fun D hD => (h D (hD.weaken hS)).trans hε

theorem OneWay.mono [Bits X] [Bits Y] [Finite X] [Nonempty X] {f : X → Y} (h : OneWay f S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    OneWay f S' ε' := fun A hA => (h A (hA.mono hS)).trans hε

theorem OneWayFamily.mono [Bits K] [Bits X] [Bits Y] [Finite X] [Nonempty X] {keys : Law K} {f : K → X → Y}
    (h : OneWayFamily keys f S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : OneWayFamily keys f S' ε' :=
  fun A hA => (h A (hA.mono hS)).trans hε

theorem CollisionResistant.mono [Bits K] [Bits X] {keys : Law K} {f : K → X → Y} (h : CollisionResistant keys f S ε)
    (hS : S' ≤ S) (hε : ε ≤ ε') : CollisionResistant keys f S' ε' := fun A hA => (h A (hA.mono hS)).trans hε

theorem Pseudorandom.mono [Bits Y] [Finite Y] [Nonempty Y] {μ : Law Y} (h : Pseudorandom μ S ε) (hS : S' ≤ S)
    (hε : ε ≤ ε') : Pseudorandom μ S' ε' := Indist.mono h hS hε

section
variable [Finite K] [Nonempty K] [Bits X] [Finite X] [Bits Y] [Finite Y] [Nonempty Y]

theorem PRF.mono {F : K → X → Y} (h : PRF F S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : PRF F S' ε' := OracleIndist.mono h hS hε

theorem WeakPRF.mono [Nonempty X] {F : K → X → Y} {q : ℕ} (h : WeakPRF F q S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    WeakPRF F q S' ε' := Indist.mono h hS hε

theorem PRP.mono {E : K → Equiv.Perm X} (h : PRP E S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : PRP E S' ε' :=
  OracleIndist.mono h hS hε

theorem StrongPRP.mono {E : K → Equiv.Perm X} (h : StrongPRP E S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : StrongPRP E S' ε' :=
  OracleIndist.mono h hS hε

omit [Bits X] [Finite X] in
theorem Puncturable.Secure.mono [Bits K'] {F : Puncturable K K' X Y} (h : F.Secure S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    F.Secure S' ε' := fun x => (h x).mono hS hε

theorem KEM.CPA.mono [Bits PK] [Bits C] [Bits K] {E : KEM PK SK C K} (h : E.CPA S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    E.CPA S' ε' := Indist.mono h hS hε

theorem KEM.CCA.mono [Bits PK] [Bits C] [Bits K] {E : KEM PK SK C K} (h : E.CCA S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    E.CCA S' ε' := fun A hA => (h A (hA.weaken hS)).trans hε

theorem Protocol.Secure.mono [Bits M] [Bits K] {P : Protocol A B M K} (h : P.Secure S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    P.Secure S' ε' := Indist.mono h hS hε

end

namespace Encryption
variable {E : Encryption PK SK M C}

theorem Correct.mono (h : E.Correct ε) (hε : ε ≤ ε') : E.Correct ε' := fun m => (h m).trans hε

theorem CorrectForMostKeys.mono (h : E.CorrectForMostKeys ε) (hε : ε ≤ ε') : E.CorrectForMostKeys ε' := le_trans h hε

variable [Bits PK] [Bits C]

theorem Hides.mono (h : E.Hides S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : E.Hides S' ε' := fun m m' => (h m m').mono hS hε

theorem CPA.mono [Bits M] (h : E.CPA S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : E.CPA S' ε' :=
  fun m m' hm hm' => (h m m' (hm.mono hS) (hm'.mono hS)).mono hS hε

theorem CCA.mono [Bits M] (h : E.CCA S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : E.CCA S' ε' :=
  fun σ A B hA hB => (h σ A B (hA.weaken hS) (hB.weaken hS)).trans hε

end Encryption

theorem Obfuscator.Correct.mono {l s m : ℕ} {O : Obfuscator l s m X} (h : O.Correct ε) (hε : ε ≤ ε') : O.Correct ε' :=
  fun C => (h C).trans hε

theorem Obfuscator.Hides.mono [Bits X] {l s m : ℕ} {O : Obfuscator l s m X} (h : O.Hides S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    O.Hides S' ε' := fun C C' eq => (h C C' eq).mono hS hε

theorem NoisyEquations.SearchHard.mono [Semiring R] [Fintype Y] [Finite X] [Bits R] {P : NoisyEquations R X Y}
    (h : P.SearchHard S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : P.SearchHard S' ε' := Unpredictable.mono h hS hε

theorem NoisyEquations.DecisionHard.mono [Semiring R] [Fintype Y] [Finite X] [Bits R] [Finite R] {P : NoisyEquations R X Y}
    (h : P.DecisionHard S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : P.DecisionHard S' ε' := Indist.mono h hS hε

/-- Weakens the hypothesis `h`, a combination of security claims, along the inequalities `hS` and `hε`. -/
syntax "weaken_claim " term:max term:max term:max : tactic
macro_rules
  | `(tactic| weaken_claim $h $hS $hε) => `(tactic| first
    | with_reducible exact $h
    | (with_reducible refine And.intro ?_ ?_); (weaken_claim ($h).1 $hS $hε); (weaken_claim ($h).2 $hS $hε)
    | (with_reducible refine fun x => ?_); first
      | weaken_claim ($h x) $hS $hε
      | weaken_claim ($h (le_trans x $hS)) $hS $hε
    | with_reducible exact le_trans $h $hε
    | with_reducible exact le_trans $hS $h
    | exact ($h).mono $hS $hε
    | exact ($h).mono $hε)

/-- Proves `Monotonic P` when `P` is built from the library's notions with `∧` and `∀`. -/
macro "monotonic" : tactic =>
  `(tactic| (intro _ _ _ _ _ h hS hε; beta_reduce at h ⊢; weaken_claim h hS hε))

example (E : ∀ n, Encryption (Str n) (Str n) F2 (Str n)) (δ : ℕ → ℝ) :
    Monotonic fun n S ε => δ n ≤ ε ∧ (E n).Correct ε ∧ (E n).Hides S ε ∧ ∀ m ≤ S, (lpn n m (δ n)).SearchHard S ε := by
  monotonic

end Cryptography
