import WalkingOut.Definitions.KeyAgreement
import Shared.LinearAlgebra.Definitions.Growth

/-!
# Computational walks, and protocols relative to an oracle (Section 10)

A computational walk has no group and no codes. It has a sampler for strings at each height, a map that masks a string
again, a map that makes a random move, and a test that tells the bottom (height 0) from the top (height `R`). Every
string also has a clock, which each operation advances. All circuits may use the extra gates `O`.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Filter
export Shared (PolyBounded)

/-- An oracle is a function from strings to bits. -/
abbrev Oracle : Type := ∀ m, Str m → F2

/-- Its gates. As in the paper, a gate costs its number of input wires, with no surcharge. The library lets such a gate
negate its inputs for free, which changes sizes by a factor of at most 2. -/
def Oracle.gates (O : Oracle) : GateSet := fun surcharge m g => surcharge = 0 ∧ g = O m

/-- `f = ω(log ℓ)`. -/
def SuperLog (f : ℕ → ℕ) : Prop := (fun ℓ : ℕ => Real.log ℓ) =o[atTop] fun ℓ => (f ℓ : ℝ)

/-! ## Computational walks (Definition 10.1) -/

/-- The maps of a walk at one length. Moves have `a` bits, strings `s` bits and coins `c` bits; `j` is a clock and `t` a
height. -/
structure WalkMaps (a s c : ℕ) where
  /-- Corr: `correct t m` is 1 if the move `m` leads from height `t` to height `t - 1`. -/
  correct : ℕ → Str a → F2
  /-- `fresh j t` is Fresh_j on the tag `t`. -/
  fresh : ℕ → ℕ → Str c → Str s
  /-- `miss j t` is Fresh_j on the tag `(t, m)`, when the move `m` is not correct. -/
  miss : ℕ → ℕ → Str a × Str c → Str s
  /-- Remask_j. -/
  remask : ℕ → Str s × Str c → Str s
  /-- Step_j. -/
  step : ℕ → Str s × Str c → Str s
  /-- End: the test for the bottom, at the last clock. -/
  atBottom : Str s → F2

namespace WalkMaps
variable {a s c : ℕ} (W : WalkMaps a s c) (O : GateSet)

/-- Fresh_j on the tag `(t, m)`, which is the tag `t - 1` if `m` is correct. -/
def moved (j t : ℕ) (m : Str a) (r : Str c) : Str s :=
  if W.correct t m = 1 then W.fresh j (t - 1) r else W.miss j t (m, r)

/-- A uniform move and two independent uniform strings of coins. -/
abbrev draw (a c : ℕ) : Law (Str a × Str c × Str c) := unif _

/-- At heights 0 to `R` and clocks 1 to `T`, all lengths and circuit sizes are at most `Z`, and a uniform move is
correct with probability at least `1 / P`. -/
structure Sized (R P T Z : ℕ) : Prop where
  short : a ≤ Z ∧ s ≤ Z ∧ c ≤ Z
  succeeds : ∀ t, 1 ≤ t → t ≤ R → 1 / (P : ℝ) ≤ (unif (Str a)).pr fun m => W.correct t m = 1
  correct : ∀ t, 1 ≤ t → t ≤ R → HasCircWith O (W.correct t) Z
  fresh : ∀ j t, 1 ≤ j → j ≤ T → t ≤ R → HasCircWith O (W.fresh j t) Z
  miss : ∀ j t, 1 ≤ j → j ≤ T → 1 ≤ t → t ≤ R → HasCircWith O (W.miss j t) Z
  remask : ∀ j, 1 ≤ j → j < T → HasCircWith O (W.remask j) Z
  step : ∀ j, 1 ≤ j → j < T → HasCircWith O (W.step j) Z
  atBottom : HasCircWith O W.atBottom Z

/-- (End test) The test accepts the bottom and rejects the top, each except with probability `δ`. -/
def Ends (R T : ℕ) (δ : ℝ) : Prop :=
  ((unif (Str c)).pr fun r => W.atBottom (W.fresh T 0 r) ≠ 1) ≤ δ ∧
    ((unif (Str c)).pr fun r => W.atBottom (W.fresh T R r) = 1) ≤ δ

/-- Four pairs of distributions that circuits of size `S` distinguish with advantage at most `ε`. The clock and the
height are fixed, so the distinguisher knows them. -/
structure Hides (R T S : ℕ) (ε : ℝ) : Prop where
  /-- (Re-randomization) A string masked again looks like a fresh string at its height. -/
  remask : ∀ j t, 1 ≤ j → j < T → t ≤ R →
    ((draw a c).map fun (_, r, r') => (W.fresh j t r, W.remask j (W.fresh j t r, r'))) ≈[O; S, ε]
      (draw a c).map fun (_, r, r') => (W.fresh j t r, W.fresh (j + 1) t r')
  /-- (Re-randomization) The same holds for the result of a known move. -/
  remaskMoved : ∀ j t, 1 ≤ j → j < T → 1 ≤ t → t ≤ R →
    ((draw a c).map fun (m, r, r') => (m, W.moved j t m r, W.remask j (W.moved j t m r, r'))) ≈[O; S, ε]
      (draw a c).map fun (m, r, r') => (m, W.moved j t m r, W.moved (j + 1) t m r')
  /-- (Step) A step from a given string looks like a fresh sample of the result of a uniform move. -/
  step : ∀ j t, 1 ≤ j → j < T → 1 ≤ t → t ≤ R →
    ((draw a c).map fun (_, r, r') => (W.fresh j t r, W.step j (W.fresh j t r, r'))) ≈[O; S, ε]
      (draw a c).map fun (m, r, r') => (W.fresh j t r, W.moved (j + 1) t m r')
  /-- (Top) At the top, the result of a uniform move looks like a string that was not moved. -/
  top : ∀ j, 1 ≤ j → j ≤ T →
    ((draw a c).map fun (m, r, _) => W.moved j R m r) ≈[O; S, ε] (draw a c).map fun (_, r, _) => W.fresh j R r

end WalkMaps

/-- A computational walk of `R` steps whose moves are correct with probability at least `p = 1 / P`. It has polynomial
size, negligible error, and negligible advantages against polynomial size. The last clock at length `ℓ` is `R ℓ * ℓ`. -/
structure IsComputationalWalk (O : GateSet) (R P : ℕ → ℕ) {a s c : ℕ → ℕ}
    (W : ∀ ℓ, WalkMaps (a ℓ) (s ℓ) (c ℓ)) : Prop where
  pos : ∀ ℓ, 0 < R ℓ ∧ 0 < P ℓ
  poly : PolyBounded R ∧ PolyBounded P
  sized : ∃ Z, PolyBounded Z ∧ ∀ ℓ, (W ℓ).Sized O (R ℓ) (P ℓ) (R ℓ * ℓ) (Z ℓ)
  ends : Polynomially fun ℓ _ δ => (W ℓ).Ends (R ℓ) (R ℓ * ℓ) δ
  hides : Polynomially fun ℓ S ε => (W ℓ).Hides O (R ℓ) (R ℓ * ℓ) S ε

/-! ## Protocols -/

/-- A protocol for one key bit, with `n` bits of coins for each party and messages of `n` bits. Shorter ones are
padded. -/
abbrev BitProtocol (n : ℕ) : Type := Protocol (Str n) (Str n) (Str n) F2

/-- As `Secure`, for an eavesdropper who has the extra gates `O` (see `secureWith_noGates`). -/
def SecureWith {V : Type} [Bits V] (O : GateSet) (P : Law (Outcome V)) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ E : V → Bool, HasCircWith O E S → (P.pr fun o => E o.view = o.bob) ≤ 1 / 2 + ε

/-- Relative to `O`, there is key agreement in `k ℓ` messages: a protocol of polynomial size and negligible error,
against which every eavesdropper of polynomial size has negligible advantage. -/
def AgreementIn (O : GateSet) (k : ℕ → ℕ) : Prop :=
  ∃ (n : ℕ → ℕ) (P : ∀ ℓ, BitProtocol (n ℓ)), PolyBounded n ∧
    (∀ᶠ ℓ in atTop, HasSize O (P ℓ) (n ℓ) ∧ (P ℓ).messages ≤ k ℓ) ∧
    Polynomially fun ℓ S ε => (P ℓ).error ≤ ε ∧ SecureWith O (execution (P ℓ)) S ε

end WalkingOut
