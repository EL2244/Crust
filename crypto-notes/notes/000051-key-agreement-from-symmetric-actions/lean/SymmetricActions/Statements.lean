import SymmetricActions.Definitions

/-! # The results of the paper

The size of a circuit counts its ancillas here, and circuits measure only at the end. An eavesdropper as in the paper is at
most a constant factor larger in this model, so the statements allow her any such factor `K`. -/

noncomputable section
namespace SymmetricActions
open Equiv Filter Complexity Cryptography

/-! ## Exponential hardness -/

/-- On every object the error is at most `2 ^ (-n)`. On an object that is `2 ^ (c n)`-hard, eavesdroppers of size
`K · 2 ^ (0.33 c n)` have advantage less than `2 ^ (-0.33 c n)`. -/
def AgreeOnHardObjects {A : Action} {n : ℕ} {M : Type} [Bits M] (Q : QuantumModel) (c K : ℝ) (P : Parties (A.Object n) M) :
    Prop :=
  ∀ x, (P.on x).error ≤ 2 ^ (-n : ℝ) ∧
    (Hard Q x (2 ^ (c * n)) → P.Secure Q x (K * 2 ^ (0.33 * c * n)) (2 ^ (-(0.33 * c * n))))

/-- **Theorem 1.1.** Every efficient action has a classical polynomial-time protocol that is exponentially secure
whenever its common input is exponentially hard for quantum circuits. -/
def ExponentialHardness : Prop :=
  ∀ A : Action, A.IsEfficient → ∀ c : ℝ, 0 < c → c < 1 / 2 →
    ∃ (m : ℕ → ℕ) (P : ∀ n, Parties (A.Object n) (Str (m n))), Parties.RunInPolyTime P ∧
      ∀ Q K, ∀ᶠ n in atTop, AgreeOnHardObjects Q c K (P n)

/-- **The action is used as a black box.** In Theorem 1.1, one pair of parties serves for all actions, and they only
relabel, send and compare objects. -/
def BlackBox : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 2 →
    ∃ P : ∀ n, BlackBoxParties n, BlackBoxParties.RunIn (fun _ => 1) P ∧
      ∀ A : Action, A.IsEfficient → ∀ Q K, ∀ᶠ n in atTop, AgreeOnHardObjects Q c K ((P n).acting (A.Object n))

/-- **Hardness is necessary** (Sections 6 and 15.3). There is a sequence of correct black-box protocols, each running in
polynomial time, such that objects are exponentially hard exactly when one of these is exponentially secure on them. -/
def HardnessIsNecessary : Prop :=
  ∃ P : ℕ → ∀ n, BlackBoxParties n, (∀ k, BlackBoxParties.RunIn (fun _ => 1) (P k)) ∧
    ∀ A : Action, A.IsEfficient → ∀ (Q : QuantumModel) (x : ∀ n, A.Object n),
      (∀ k, ∀ᶠ n : ℕ in atTop, (((P k n).acting _).on (x n)).error ≤ 2 ^ (-n : ℝ)) ∧
      ((∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Hard Q (x n) (2 ^ (c * n))) ↔
        ∃ k, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ((P k n).acting _).Secure Q (x n) (2 ^ (c * n)) (2 ^ (-(c * n))))

/-- **Corollary 1.2.** If objects can be sampled, then weak one-wayness is enough, and no common input is needed. -/
def NoCommonInput : Prop :=
  ∀ A : Action, A.IsEfficient → ∀ μ : ∀ n, Law (A.Object n), Samplable μ → ∀ c : ℝ, 0 < c → c < 1 / 2 → ∀ j : ℕ,
    ∃ (m : ℕ → ℕ) (P : ∀ n, Parties Unit (Str (m n))), Parties.RunInPolyTime P ∧
      ∀ Q (K : ℝ), ∀ᶠ n : ℕ in atTop, ((P n).on ()).error ≤ 2 ^ (-(n / 2) : ℝ) ∧
        (WeaklyOneWay Q (μ n) (2 ^ (c * n)) (1 / (n : ℝ) ^ j) →
          (P n).Secure Q () (K * 2 ^ (0.9 * c * n)) (2 ^ (-(c * n / 50))))

/-! ## Hardness `2 ^ n ^ e` for `e > 1/2` -/

/-- **Theorem 5.1.** Parties who may work for time `n ^ O(√n)` need only hardness `2 ^ n ^ e`. -/
def SubexponentialHardness : Prop :=
  ∀ A : Action, A.IsEfficient → ∀ μ : ∀ n, Law (A.Object n), Samplable μ → ∀ e : ℝ, 1 / 2 < e → e ≤ 1 →
    ∃ (m : ℕ → ℕ) (P : ∀ n, Parties Unit (Str (m n))), Parties.RunIn (fun n => n ^ Nat.sqrt n) P ∧
      ∀ Q (K : ℝ), ∀ᶠ n : ℕ in atTop, ((P n).on ()).error ≤ 2 ^ (-(n / 2) : ℝ) ∧
        (WeaklyOneWay Q (μ n) (2 ^ (n : ℝ) ^ e) (2 ^ (-√n)) →
          (P n).Secure Q () (K * 2 ^ ((n : ℝ) ^ e / 5)) (2 ^ (-((n : ℝ) ^ e / 5))))

/-- **Corollary 13.10.** The same assumption gives key agreement in the usual sense: polynomial time, negligible error,
and negligible advantage for quantum eavesdroppers of polynomial size. -/
def UsualKeyAgreement : Prop :=
  ∀ A : Action, A.IsEfficient → ∀ μ : ∀ n, Law (A.Object n), Samplable μ → ∀ e : ℝ, 1 / 2 < e → e ≤ 1 →
    ∃ (m : ℕ → ℕ) (P : ∀ n, Parties Unit (Str (m n))), Parties.RunInPolyTime P ∧
      ∀ Q, (∀ᶠ n : ℕ in atTop, WeaklyOneWay Q (μ n) (2 ^ (n : ℝ) ^ e) (2 ^ (-√n))) →
        Polynomially fun n S ε => ((P n).on ()).error ≤ ε ∧ (P n).Secure Q () S ε

/-! ## The reduction behind these theorems -/

/-- The error is always small. An eavesdropper of size `S` gives one solver of size `B · S / η² + D`, which succeeds on every
object on which her advantage is at least `η`. -/
def KeyOrAttack {A : Action} {n : ℕ} {M : Type} [Bits M] (Q : QuantumModel) (P : Parties (A.Object n) M) (B : ℝ)
    (D : ℝ := 0) : Prop :=
  (∀ x, (P.on x).error ≤ 1 / 2 ^ n) ∧
    ∀ (eve : P.Eavesdropper) (S η : ℝ), 1 ≤ S → 1 / 2 ^ n ≤ η → η ≤ 1 → Q.Computes eve S →
      ∃ solver : Solver A n, Q.Computes solver (B * S / η ^ 2 + D) ∧
        ∀ x, η ≤ P.advantage x eve → ∀ g : Perm (Fin n), 1 - 1 / 2 ^ n ≤ success solver x (g • x)

/-- A solver gives an eavesdropper who almost always finds the key, and who is larger by a factor `n ^ O(d n + 1)`. -/
def SecureOnlyIfHard (d : ℕ → ℕ) (P : ∀ n, BlackBoxParties n) : Prop :=
  ∀ A : Action, A.IsEfficient → ∃ C : ℕ, ∀ Q, ∀ n, 2 ≤ n → ∀ (x : A.Object n) (T : ℝ), 1 ≤ T →
    ((P n).acting (A.Object n)).Secure Q x (T * (n : ℝ) ^ (C * (d n + 1))) (1 / 2 - 2 / 2 ^ n) → Hard Q x T

/-- **Either a key or an attack, and never both** (Theorem 15.4 and Proposition 15.5). Up to a factor `2 ^ o(n)` and an added
`2 ^ (δ n)`, breaking these polynomial-time parties on an object is as hard as undoing its relabelings. -/
def EitherKeyOrAttack : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ P : ∀ n, BlackBoxParties n, BlackBoxParties.RunIn (fun _ => 1) P ∧ SecureOnlyIfHard (fun _ => 0) P ∧
      ∀ A : Action, A.IsEfficient → ∀ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        KeyOrAttack Q ((P n).acting (A.Object n)) (2 ^ (ε * n)) (2 ^ (δ * n))

/-- **From random pairs to all pairs** (Proposition 15.5, Step 1). On a hard object, smaller circuits rarely undo a random
relabeling. With `SecureOnlyIfHard`, a solver of size `T` that succeeds with probability `1 / T` gives an eavesdropper of size
`T² · poly(n)`. -/
def HardOnAverage : Prop :=
  ∀ A : Action, A.IsEfficient → ∃ C : ℕ, ∀ Q, ∀ n, 2 ≤ n → ∀ (x : A.Object n) (T : ℝ), 1 ≤ T → Hard Q x (T ^ 2 * (n : ℝ) ^ C) →
    ∀ solver : Solver A n, Q.Computes solver T → ((unif (Perm (Fin n))).ex fun g => success solver x (g • x)) < 1 / T

/-! ## What a quantum computer can do to any action -/

/-- **Small classes are easy** (the bound (2.1)). Given a coloring of the points whose classes have at most `m` points, a
circuit of size `4 ^ m · n ^ O(√n)` undoes any relabeling that preserves the colors. -/
def SmallClasses : Prop :=
  ∀ A : Action, A.IsEfficient → ∀ Q : QuantumModel, ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    ∃ search : (Fin n → Fin n) × A.Object n × A.Object n → Law (Perm (Fin n)),
      Q.Computes search (4 ^ m * (n : ℝ) ^ (C * Nat.sqrt n)) ∧
      ∀ color : Fin n → Fin n, (∀ i, Finset.card {p | color p = i} ≤ m) →
        ∀ (x : A.Object n) (g : Perm (Fin n)), (∀ p, color (g p) = color p) →
          1 - 1 / 2 ^ n ^ 2 ≤ (search (color, x, g • x)).pr fun h => h • x = g • x

/-- **No action is harder than about `4 ^ n`:** one circuit of size `2 ^ (2 n + o(n))` solves all pairs. -/
def AtMostExponential : Prop :=
  ∀ A : Action, A.IsEfficient → ∀ Q : QuantumModel, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ solver : Solver A n, Q.Computes solver (2 ^ ((2 + ε) * n)) ∧
      ∀ x (g : Perm (Fin n)), 1 - 1 / 2 ^ n ^ 2 ≤ success solver x (g • x)

/-! ## The easiest false symmetry -/

/-- After a shuffle by `U`, circuits of size `S` cannot tell with advantage above `ε` whether `α` was applied to `x`. -/
def Hides {A : Action} {n : ℕ} (U : Subgroup (Perm (Fin n))) (α : Perm (Fin n)) (x : A.Object n) (S : ℕ) (ε : ℝ) : Prop :=
  (law fun u : U => u.1 • x) ≈[S, ε] law fun u : U => u.1 • α • x

/-- **Diffie–Hellman on two halves** (the illustration in Section 4.1, for classical circuits). Alice's shuffles `U` hide `α`,
and Bob's shuffles `V` hide `β`. Whatever one party applies commutes with whatever the other applies, except that the order
of `α` and `β` matters to `x`. Then Eve finds the string of the common key only about half the time. Here `T` is the cost of
one relabeling. -/
def TwoHalves : Prop :=
  ∀ (A : Action) (n : ℕ) (x : A.Object n) (U V : Subgroup (Perm (Fin n))) (α β : Perm (Fin n)) (S T : ℕ) (ε : ℝ),
    (∀ g : Perm (Fin n), HasCirc (fun y : A.Object n => g • y) T) →
    (∀ u ∈ U, ∀ v ∈ V, Commute u v ∧ Commute u β ∧ Commute α v) → α • β • x ≠ β • α • x →
    Hides U α x (S + T + 2 * A.length n) ε → Hides V β x (S + T + 2 * A.length n) ε →
    Unpredictable (law fun ((u, v) : U × V) => ((u.1 • x, v.1 • x), (u.1 • v.1 • x).val)) S (1 / 2 + 2 * ε)

end SymmetricActions
