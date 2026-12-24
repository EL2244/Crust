import KRW.Definitions

/-!
# The steps of the argument

The paper's front page tells why the conjecture fails, and makes several claims on the way. They are stated here in its order,
each after the definitions that it needs. The theorems of `KRW.Statements` can be read and trusted without this file.

All security is measured against `Δ M u`, the cost of inverting a matrix of dimension `2ᵘ`. The lower bounds have force only if
it grows faster than `u`, and evaluating `f` on puzzles saves depth only if it grows faster than `u log u`. This is believed but
not known. Theorem 1.1 need not assume it, because it would follow if that theorem were false.
-/

noncomputable section

namespace KRW

open Filter Matrix

variable {l t m n : ℕ}

/-! ## Apply `f` first, decrypt later -/

/-- The positions above the diagonal of an `l × l` matrix. -/
abbrev AboveDiagonal (l : ℕ) : Type := {p : Fin l × Fin l // p.1 < p.2}

/-- The matrix with the given bits above the diagonal, ones on it and zeros below it. -/
def unitriangular (x : AboveDiagonal l → Bool) : Matrix (Fin l) (Fin l) (ZMod 2) :=
  .of fun i j => if h : i < j then toF2 (x ⟨(i, j), h⟩) else if i = j then 1 else 0

/-- The bits of a puzzle, which is a public key `(U, B)` and a ciphertext `(Y, Z)`. -/
inductive PuzzleBit (l t : ℕ)
  | U (p : AboveDiagonal l)
  | B (r : Fin t) (a : Fin l)
  | Y (a : Fin l) (c : Fin t)
  | Z (r c : Fin t)
deriving DecidableEq, Fintype

/-- The puzzle `x` encrypts the bit `μ` (Definition 9.2). -/
def Hides (x : PuzzleBit l t → Bool) (μ : Bool) : Prop :=
  let U := unitriangular fun p => x (.U p)
  let B := Matrix.of fun r a => toF2 (x (.B r a))
  let Y := Matrix.of fun a c => toF2 (x (.Y a c))
  let Z := Matrix.of fun r c => toF2 (x (.Z r c))
  Z = B * U⁻¹ * Y + toF2 μ • 1

/-- The partial function `Rec`. It is defined on the valid puzzles, those that encrypt some bit, and its value is that bit,
which is unique if `t ≥ 1`. -/
def recover (l t : ℕ) : PartialFn (PuzzleBit l t) := fun x => ⟨∃ μ, Hides x μ, Exists.choose⟩

/-- **Theorem 9.3(b).** Any `f` is evaluated on the ciphertexts at a cost of about `2m`. This and the cost of opening a puzzle
combine as a maximum instead of a sum. -/
def MaximumInsteadOfSum : Prop :=
  ∃ C : ℕ, ∀ (M : Measure) (m u t : ℕ) (f : BoolFn (Fin m)), 2 ≤ m → m * 2 ^ u ≤ t →
    M.ofPartial (f.toPartial ⋄ₚ recover (2 ^ u) t) ≤ max (M.ofPartial (recover (2 ^ u) t)) (2 * m) + C * (lg m * lg t)

/-! ## Any attack inverts matrices -/

/-- The bits of a unitriangular matrix `U`, a row `b` and a column `y`. -/
inductive InversionBit (l : ℕ)
  | U (p : AboveDiagonal l)
  | b (i : Fin l)
  | y (j : Fin l)
deriving DecidableEq, Fintype

/-- `Inv(U, b, y) = b U⁻¹ y`. -/
def inversionFn (l : ℕ) : BoolFn (InversionBit l) := fun x =>
  (fun i => toF2 (x (.b i))) ⬝ᵥ ((unitriangular fun p => x (.U p))⁻¹ *ᵥ fun j => toF2 (x (.y j))) = 1

/-- The cost of inversion in dimension `2ᵘ` (Definition 8.2). -/
def Δ (M : Measure) (u : ℕ) : ℝ := M.of (inversionFn (2 ^ u))

/-- **Lemma 8.3(a)**, last part. Inversion costs `O(u²)`. -/
def InversionIsAtMostQuadratic : Prop := ∀ (M : Measure) (u : ℕ), Δ M u ≤ 2 * u ^ 2 + 4 * u + 1

/-- **Proposition 9.11**, which contains Theorem 9.3(a). Opening a puzzle costs as much as inversion, up to a constant times
the logarithm of its size. -/
def OpeningIsOneInversion : Prop :=
  ∃ C : ℕ, ∀ (M : Measure) (u t : ℕ), 1 ≤ t →
    Δ M u - C * lg (2 * 2 ^ u * t) ≤ M.ofPartial (recover (2 ^ u) t) ∧ M.ofPartial (recover (2 ^ u) t) ≤ Δ M u + 2

/-- **Lemma 9.9**, for an attacker who is given the puzzle. Even to be right on a fraction `1/2 + 1/s` of the valid puzzles saves
only `O(log s)` more. -/
def EveryAttackInverts : Prop :=
  ∃ C : ℕ, ∀ (M : Measure) (u t s : ℕ) (attack : BoolFn (PuzzleBit (2 ^ u) t)), 1 ≤ t → 2 ≤ s →
    let g := recover (2 ^ u) t
    1 / 2 + 1 / (s : ℝ) ≤ ((unif _).cond (· ∈ g.Dom)).pr (fun x => attack x ∈ g x) →
      Δ M u - C * lg (s * 2 ^ u * t) ≤ M.of attack

/-! ## If the scheme is insecure, the conjecture fails anyway -/

/-- The composition, with its variables numbered block after block. -/
def stack (f : BoolFn (Fin m)) (g : BoolFn (Fin n)) : BoolFn (Fin (m * n)) :=
  fun x => (f ⋄ g) fun v => x (finProdFinEquiv v)

/-- `IsTower k h f`: the function `f` is a composition of `h` functions on `k` bits. -/
inductive IsTower (k : ℕ) : ℕ → ∀ {n : ℕ}, BoolFn (Fin n) → Prop
  | id : IsTower k 0 fun x : Fin 1 → Bool => x 0
  | layer (f : BoolFn (Fin k)) : IsTower k 1 f
  | stack {h h' m n : ℕ} {f : BoolFn (Fin m)} {g : BoolFn (Fin n)} :
      IsTower k h f → IsTower k h' g → IsTower k (h + h') (stack f g)

/-- **Lemma 8.6**, by the algorithm of Cook and Mertz. A tower of at most `k` layers costs no more than one inversion of
moderate size. -/
def TowerIsOneInversion : Prop :=
  ∀ (M : Measure) (k h n u : ℕ) (f : BoolFn (Fin n)), IsTower k h f → 2 ≤ k → h ≤ k → 10 * k * lg k ≤ u → M.of f ≤ Δ M u

/-- Inversion is deep enough for the scheme to be secure. -/
def InversionIsDeep (M : Measure) : Prop := ∃ γ > (0 : ℝ), ∀ᶠ u : ℕ in atTop, (u : ℝ) ^ (1 + γ) ≤ Δ M u

/-- **Lemma 11.5**, and the same for the weak conjecture. Even these weak readings build deep towers, and so make inversion
deep. -/
def ConjectureMakesInversionDeep : Prop :=
  (∀ M : Measure, Minimum M .total ∨ EveryInner M .total ∨ SelfComposition M .total → InversionIsDeep M) ∧
    (WeakConjecture → InversionIsDeep .depth)

/-! ## A puzzle that is quicker to check than to open -/

open Classical in
/-- **Lemma 10.2(b)**, first part. A chain is checked in about the depth of an AND of `N` bits. -/
def ChainIsQuickToCheck : Prop :=
  ∃ C : ℕ, ∀ N l t : ℕ, 2 ≤ t → l ≤ t → D (fun x : ChainBit N l t → Bool => Chain.Consistent x) ≤ lg N + C * lg t

/-- **Proposition 10.3.** Secure ciphertexts do not make the XOR of the `N` shares easier: it still needs `N² / 4` leaves. -/
def ChainIsSlowToOpen : Prop :=
  ∃ K : ℕ, ∀ u t N : ℕ, 2 * 2 ^ u ≤ t → 1 ≤ N → K * lg (N * t) ≤ Δ .depth u → N ^ 2 < 4 * L (chain N (2 ^ u) t)

/-- **Proposition 10.5.** Checks that finish halfway are early enough. The depth is the maximum of `2m` for evaluating `f` and
`2 log N` for the XOR, which a secure chain needs anyway. -/
def MaximumOnChains : Prop :=
  ∃ C : ℕ, ∀ (m N l : ℕ) (f : BoolFn (Fin m)), 2 ≤ m → 1 ≤ l →
    D (f ⋄ chain N l (m * l)) ≤ 2 * max (m : ℝ) (lg N) + C * (lg m * lg (m * l))

end KRW
