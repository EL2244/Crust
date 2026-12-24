import ThreeXors.Definitions.GeneralTheorem
import ThreeXors.Definitions.QuasiPolynomial

/-! # The general theorem and standard LPN, in the working definitions

The general theorem comes in two halves. `PadsGivePublicKeys` leads from pads, (Function) and (Hint) to encryption
and obfuscation, and `MatrixGivesPads` leads from (Matrix) to pads. Between the two halves, this file states further
sufficient conditions for pads. It ends with the two results on standard LPN, `LowRate` and `ConstantRate`.

Hardness "at level L" means size 2^L and advantage 2^-L. The constants κ, c₀, a₀ and a of the former, and the
constants C and A for standard LPN, are existentially quantified and differ from the paper's. -/

namespace Generic
open ThreeXors CircuitObfuscation Classical

/-! ## Running time and obfuscators -/

/-- One machine computes f i for every index i that satisfies Ok, in 2^(c · n i) steps for one constant c. Its input
consists of the numbers `args i` in unary, each followed by 0, and then the argument x. -/
def Runs {ι : Type} (Ok : ι → Prop) (args : ι → List Nat) (n : ι → Nat) {a b : ι → Nat}
    (f : ∀ i, Bits (Fin (a i)) → Bits (Fin (b i))) : Prop :=
  ∃ (M : Machine) (c : Nat), ∀ i, Ok i → ∀ x,
    let cfg := M.after (((args i).flatMap fun k => List.replicate k true ++ [false]) ++ str x) (2 ^ (c * n i))
    cfg.l = none ∧ cfg.stk M.k₁ = (str (f i x)).map M.out

/-- An obfuscator for `Code l t` whose two maps also read a common random string. This string, the coins and the
obfuscated programs have B bits each. -/
structure Setup (B l t : Nat) : Type where
  obf : Bits (Fin (B + (4 * (l + t + t) ^ 2 + B))) → Bits (Fin B)
  eval : Bits (Fin (B + (B + l))) → Bits (Fin t)
/-- The obfuscator for the common random string w. -/
def Setup.fix {B l t : Nat} (O : Setup B l t) (w : Bits (Fin B)) : Obfuscator l t :=
  ⟨B, B, fun x => O.obf (append w x), fun x => O.eval (append w x)⟩
/-- No adversary of size s distinguishes obfuscations of two circuits with the same function with advantage
above ε. -/
def Hides {l t : Nat} (O : Obfuscator l t) (s : Nat) (ε : Rat) : Prop := ∀ c c' : Code l t, run c = run c' →
  Ind (bits O.coins) (fun ρ => O.obf (append c ρ)) (bits O.coins) (fun ρ => O.obf (append c' ρ)) s ε

/-! ## Families of schemes and obfuscators

The families are indexed by all i that satisfy Ok, and their running times are meant in the sense of `Runs`. The
proposition `H i β` is the assumption for security against size 2^β. In the comments of this section, n and m stand
for `n i` and `m i`. -/

section
variable {ι : Type} (Ok : ι → Prop) (args : ι → List Nat) (a₀ : Nat) (n m : ι → Nat) (H : ι → Nat → Prop)

/-- There is a family of schemes that encrypt one bit and run in time 2^O(n). Secret keys, public keys, encryption
coins and ciphertexts have 2^(a₀ n) bits. Without any assumption, all keys but a fraction 2^(-2^m) decrypt every
honest ciphertext correctly. Scheme i is CCA2-secure at every level β ≤ 2^m for which `H i β` holds. -/
def Encrypts : Prop := ∃ S : ι → Scheme,
  Runs Ok args n (fun i => (S i).key) ∧ Runs Ok args n (fun i => (S i).enc) ∧ Runs Ok args n (fun i => (S i).dec) ∧
  ∀ i, Ok i →
    (∀ b ∈ [(S i).coins, (S i).keyLen, (S i).encCoins, (S i).ctLen], b = 2 ^ (a₀ * n i)) ∧
    prob (bits (S i).coins) (fun ρ => ∃ μ r,
      (S i).dec (append ρ ((S i).ct μ ρ r)) ≠ append (fun _ => 1) μ) ≤ inv (2 ^ m i) ∧
    ∀ β ≤ 2 ^ m i, H i β → (S i).CCA (2 ^ β)

/-- There is a family of obfuscators, for all i and all l, t ≤ 2^m, that run in time 2^O(n). Common random strings,
coins and obfuscated programs have 2^(a₀ n) bits. All common random strings but a fraction 2^(-2^m) give an
obfuscator that is perfectly correct, and secure against size 2^β with advantage 2^(l - β) for every β for which
`H i β` holds. -/
def Obfuscates : Prop := ∃ O : (q : ι × Nat × Nat) → Setup (2 ^ (a₀ * n q.1)) q.2.1 q.2.2,
  let Ok' := fun ((i, l, t) : ι × Nat × Nat) => Ok i ∧ l ≤ 2 ^ m i ∧ t ≤ 2 ^ m i
  let args' := fun ((i, l, t) : ι × Nat × Nat) => args i ++ [l, t]
  Runs Ok' args' (fun q => n q.1) (fun q => (O q).obf) ∧ Runs Ok' args' (fun q => n q.1) (fun q => (O q).eval) ∧
  ∀ q, Ok' q → prob (bits _) (fun w => ¬(((O q).fix w).Keeps ∧
    ∀ β, H q.1 β → Hides ((O q).fix w) (2 ^ β) (((2 ^ q.2.1 : Nat) : Rat) * inv β))) ≤ inv (2 ^ m q.1)

/-- Both the encryption schemes and the obfuscators exist. -/
def Objects : Prop := Encrypts Ok args a₀ n m H ∧ Obfuscates Ok args a₀ n m H
end

/-! ## From pads to public keys

A setting is a pair (W, j) that satisfies `Setting c₀ W j`. From here on, the comments write ω for 2^j, E for `E κ`
and U for `U κ j`, so that U = ω^E. -/

variable (κ c₀ : Nat)

/-- The general construction. There are constants a₀ and a such that `Objects` holds for the family of all settings
(W, j) and all m ≥ c₀, with n = U² m. The assumption for security against size 2^β is `Hypothesis` at level
a (β + n), both for z = m and for z = U m. -/
def Construction : Prop := ∃ a₀ a,
  Objects (fun ((W, j, m) : Nat × Nat × Nat) => Setting c₀ W j ∧ c₀ ≤ m)
    (fun (W, j, m) => [W, j, m]) a₀ (fun (_, j, m) => U κ j ^ 2 * m) (fun (_, _, m) => m)
    fun (W, j, m) β => ∀ z ∈ [m, U κ j * m], Hypothesis κ W j z (a * (β + U κ j ^ 2 * m))

/-- For every fixed setting, `Hypothesis` gives the conclusions `Poly` in the polynomial case and `Subexp` in the
subexponential case. -/
def ForFixedSetting : Prop := ∀ W j, Setting c₀ W j → Gives (Hypothesis κ W j)

/-- Here the settings grow with n. Take exponents α = a/d < 1, γ = g/d > 1 and δ = e/d > 1, and an exponent β = b/d
below γ and δ. There is a polynomial-time scheme that, for all large t, is CCA2-secure at every level L ≤ (log t)^β
if the following two assumptions hold.
(1) For all large y, the hint problem with 2^y hidden bits is hard at every level L ≤ y^γ.
(2) For every q > 0, all large n and every L ≤ n^δ, there are pads and a weak pseudorandom function. The pads exist
at level L - n for all settings and all z ≥ c₀ with U z = n, ω ≥ n^(1/q) and z ≥ n^α. The function is as in
`ShallowWeakPrf n w D L`, for some w ≤ n^α and D ≤ n^(1/q). -/
def ForGrowingSettings : Prop := ∀ a b g e d, a < d → d < g → d < e → b < g → b < e → ∃ S : Nat → Scheme,
  PolyTime _ _ (fun t => (S t).key) ∧ PolyTime _ _ (fun t => (S t).enc) ∧ PolyTime _ _ (fun t => (S t).dec) ∧
  ((∃ N, ∀ y ≥ N, ∀ L, L ^ d ≤ y ^ g → HintIsHard y L) →
    (∀ q, 0 < q → ∃ N, ∀ n ≥ N, ∀ L, L ^ d ≤ n ^ e →
      (∀ W j z, Setting c₀ W j → c₀ ≤ z → U κ j * z = n → n ≤ (2 ^ j) ^ q → n ^ a ≤ z ^ d →
        PadsAt κ j z (L - n)) ∧
      ∃ w D, w ^ d ≤ n ^ a ∧ D ^ q ≤ n ∧ ShallowWeakPrf n w D L) →
    ∃ N, ∀ t ≥ N, ∀ L, L ^ d ≤ t.log2 ^ b → (S t).CCA (2 ^ L))

/-- **From pads to public keys.** There are constants κ and c₀ that satisfy `Large` and for which the three
statements above hold: the general construction, its form for a fixed setting, and its form for growing settings. -/
def PadsGivePublicKeys : Prop :=
  ∃ κ c₀, Large κ c₀ ∧ Construction κ c₀ ∧ ForFixedSetting κ c₀ ∧ ForGrowingSettings κ c₀

/-! ## Further sufficient conditions for pads

These conditions share the bounds in `Room`. They have 256 where the paper has 34, which is a stronger condition. -/

/-- The conditions on the numbers. Under those of the first line, the tree fits on n coordinates. The second line
bounds the number T of sets or blocks and the exponents τ and Λ. -/
def Room (κ j z n T τ Λ : Nat) : Prop :=
  0 < κ ∧ segments κ * (segments κ + E κ * j + 2) ≤ 2 ^ j ∧ 0 < z ∧ U κ j * z ≤ n ∧
    0 < T ∧ 2 ^ (256 * (T.log2 + 2) ^ 3) * (τ + 1) ≤ 2 ^ j ∧ Λ + 256 * (T + 1) ^ 3 ≤ 2 ^ j * z

/-- D is a rule on (R, G). It assigns T pairwise disjoint subsets of G to each point x, and these sets depend only on
the coordinates of x in R. -/
def Rule {n T : Nat} (R G : Window n) (D : Fin T → Bits (Fin n) → Window n) : Prop :=
  (∀ l x x', (∀ i, R i → x i = x' i) → D l x = D l x') ∧
    (∀ l x i, D l x i → G i) ∧ ∀ l l' x i, D l x i → D l' x i → l = l'
/-- The table f is a form for D, that is, a sum of 2^Λ products of T factors. Factor number l has the same value at x
and at every point that agrees with x outside the set `D l x`. -/
def Form {n T : Nat} (D : Fin T → Bits (Fin n) → Window n) (Λ : Nat) (f : Table n) : Prop :=
  ∃ φ : Fin (2 ^ Λ) → Fin T → Table n, (∀ ι l x x', (∀ i, ¬D l x i → x i = x' i) → φ ι l x = φ ι l x') ∧
    ∀ x, f x = sum _ fun ι => prod _ fun l => φ ι l x

/-- **Forms give pads.** Assume `Room`. Suppose that for all pairwise disjoint sets G 0, G 1, G 2 and G 3, every
rule D with T sets on (G 0, G 1) and every rule Z with two sets on (G 2, G 3), there is a keyed array F of
2^(4 ω² z) × 2^(4 ω² z) tables with two properties.
(1) It is pseudorandom for size s and advantage ε.
(2) For every key, each of its tables is the sum of a form for D with 2^Λ products and a form for Z with
2^(τ (|G 1| + ω z)) products.
Then pads exist for size s and advantage 2^(ω z) ε. -/
def FormsGivePads : Prop := ∀ κ j z n T τ Λ s ε, Room κ j z n T τ Λ →
  (∀ (G : Fin 4 → Window n) (D : Fin T → Bits (Fin n) → Window n) (Z : Fin 2 → Bits (Fin n) → Window n),
    (∀ a b i, G a i → G b i → a = b) → Rule (G 0) (G 1) D → Rule (G 2) (G 3) Z →
    ∃ (r : Nat) (F : Fin (r + 1) → Tables (4 * (2 ^ j * (2 ^ j * z))) n),
      Pseudorandom (fun k => (F k).flat) s ε ∧
      ∀ k α β, ∃ f g, Form D Λ f ∧ Form Z (τ * ((all (G 1)).length + 2 ^ j * z)) g ∧
        ∀ x, F k α β x = f x + g x) →
  Pads κ (2 ^ j) z n s (((2 ^ (2 ^ j * z) : Nat) : Rat) * ε)

/-- The map p sends some of the n coordinates to one of T blocks and one of f positions in it. The resulting string
takes these coordinates from the blocks y and the others from o. -/
def place {n T f : Nat} (p : Fin n → Option (Fin T × Fin f)) (o : Bits (Fin n)) (y : Fin T → Bits (Fin f)) :
    Bits (Fin n) :=
  fun ξ => (p ξ).elim (o ξ) fun (i, c) => y i c

/-- **An identity gives pads.** Assume `Room` with the exponents τ + 1 and Λ, and let b ≤ ω z. Suppose that for every
block length f from b to 2n there is a keyed 2^(2n) × 2^n matrix θ with two properties.
(1) It is pseudorandom for size s and advantage ε.
(2) Fix any key, any a, and any p that gives no two coordinates the same position, even in different blocks. The
entry in row (a, `place p o y`) and column x is a sum of 2^(τ f + ω z) terms e · W and of 2^Λ products of T factors h.
Here e does not depend on o, W does not depend on x, and factor number i of each product ignores block i of y.
Then pads exist for size s and advantage 2^(ω z) ε. -/
def IdentityGivesPads : Prop := ∀ κ j z n T τ Λ b s ε, Room κ j z n T (τ + 1) Λ → b ≤ 2 ^ j * z →
  (∀ f, b ≤ f → f ≤ 2 * n → ∃ (r : Nat) (θ : Fin (r + 1) → Tables n n),
    Pseudorandom (fun k => (θ k).flat) s ε ∧
    ∀ k (p : Fin n → Option (Fin T × Fin f)), (∀ ξ ξ' i i' c, p ξ = some (i, c) → p ξ' = some (i', c) → ξ = ξ') →
      ∀ a, ∃ e : Fin (2 ^ (τ * f + 2 ^ j * z)) → Bits (Fin n) → (Fin T → Bits (Fin f)) → Fin 2,
      ∀ o, ∃ (W : Fin (2 ^ (τ * f + 2 ^ j * z)) → (Fin T → Bits (Fin f)) → Fin 2)
          (h : Fin (2 ^ Λ) → Fin T → Bits (Fin n) → (Fin T → Bits (Fin f)) → Fin 2),
        (∀ ι i x y y', (∀ i', i' ≠ i → y i' = y' i') → h ι i x y = h ι i x y') ∧
        ∀ x y, θ k a (place p o y) x = (sum _ fun c => e c x y * W c y) + sum _ fun ι => prod _ fun i => h ι i x y) →
  Pads κ (2 ^ j) z n s (((2 ^ (2 ^ j * z) : Nat) : Rat) * ε)

/-- The pair (K, f) has a two-part decomposition with parameters (T, A, B). Let p list K pointers and y list T blocks,
all of f bits. Every function Φ of the K lookups `S (p a) y` is a sum of 2^A terms e · W and of 2^B products of T
factors h. Here e depends neither on Φ nor on S, W does not depend on p, and factor number i of each product ignores
block i of y. -/
def HasTwoParts (K f T A B : Nat) : Prop :=
  ∃ e : Fin (2 ^ A) → (Fin K → Bits (Fin f)) → (Fin T → Bits (Fin f)) → Fin 2,
  ∀ (Φ : Bits (Fin K) → Fin 2) (S : Bits (Fin f) → (Fin T → Bits (Fin f)) → Fin 2),
  ∃ (W : Fin (2 ^ A) → (Fin T → Bits (Fin f)) → Fin 2)
      (h : Fin (2 ^ B) → Fin T → (Fin K → Bits (Fin f)) → (Fin T → Bits (Fin f)) → Fin 2),
    (∀ ι i p y y', (∀ i', i' ≠ i → y i' = y' i') → h ι i p y = h ι i p y') ∧
    ∀ p y, Φ (fun a => S (p a) y) = (sum _ fun c => e c p y * W c y) + sum _ fun ι => prod _ fun i => h ι i p y

/-- **Two-part decompositions give pads.** Assume `Room` with the exponents τ + 1 and B + b', and let b + b' ≤ ω z.
Suppose that some 2^(2n) × 2^n lookup matrix with K lookups, pointers of b bits and at most 2^b' terms is pseudorandom
at a level L' ≥ L + ω z. Suppose also that (K, f) has a two-part decomposition with parameters (T, τ f, B) for
every f from b to 2n. Then pads exist at level L. -/
def TwoPartsGivePads : Prop := ∀ κ j z n T τ B K b b' L L',
  Room κ j z n T (τ + 1) (B + b') → b + b' ≤ 2 ^ j * z → L + 2 ^ j * z ≤ L' →
    LookupMatrix n K b b' L' → (∀ f, b ≤ f → f ≤ 2 * n → HasTwoParts K f T (τ * f) B) →
    Pads κ (2 ^ j) z n (2 ^ L) (inv L)

/-- **Settings have room.** Let κ and c₀ satisfy `Large`, and let R be the number of segments. Then every setting has
ω ≥ R (R + E j + 2), as `Room` requires, and U ≥ 24 ω². -/
def SettingsHaveRoom : Prop := ∀ κ c₀ W j, Large κ c₀ → Setting c₀ W j →
  segments κ * (segments κ + E κ * j + 2) ≤ 2 ^ j ∧ 24 * (2 ^ j) ^ 2 ≤ U κ j

/-! ## From a lookup matrix to pads -/

/-- **From a lookup matrix to pads.** Let κ and x be positive, and let c₀ be arbitrary. For every large j, the
pair (x (E j + 4), j) is a setting, and the following holds for all large z, with n = U z. If some 2^(2n) × 2^n
lookup matrix with K ≤ (8U)^x lookups, pointers of z bits and at most 2^z terms is pseudorandom at level L + ω z,
then pads exist at level L. -/
def MatrixGivesPads : Prop := ∀ κ c₀ x, 0 < κ → 0 < x →
  ∃ j₀, ∀ j ≥ j₀, Setting c₀ (x * (E κ * j + 4)) j ∧
    ∃ z₀, ∀ z ≥ z₀, ∀ K L,
      K ≤ 2 ^ (x * (E κ * j + 3)) → LookupMatrix (U κ j * z) K z z (L + 2 ^ j * z) → PadsAt κ j z L

end Generic

namespace StandardLpn
open ThreeXors CircuitObfuscation Generic

/-! ## Standard LPN with a low noise rate -/

/-- **Standard LPN with a low noise rate.** For every q > 0 there is a constant C with the following property.
Consider LPN in dimension 2^(q ζ) with 2^(C ζ) samples, and with any rates a(ζ)/b(ζ) that are at most 2^-ζ for ζ ≥ 2.
(a) If for every i it is hard at level i ζ for all large ζ, then the conclusions in the polynomial case hold.
(b) If for some r > 0 it is hard at level 2^⌊ζ/r⌋ for all large ζ, then those in the subexponential case hold. -/
def LowRate : Prop := ∀ q, 0 < q → ∃ C, ∀ a b : Nat → Nat, (∀ ζ ≥ 2, 0 < b ζ ∧ a ζ * 2 ^ ζ ≤ b ζ) →
  Gives fun ζ L => Hard (2 ^ (q * ζ)) (2 ^ (C * ζ)) (a ζ) (b ζ) L

/-! ## Standard LPN with a constant noise rate -/

/-- The assumption for security against size 2^β. It says that β ≤ 2^x and that, for some rate a/b whose bias
1 - 2a/b is at least x^(-1/4), LPN in dimension 2^x with 2^(x^A) samples is hard at level A β + x^A. -/
def At (A x β : Nat) : Prop :=
  β ≤ 2 ^ x ∧ ∃ a b, 2 * a < b ∧ b ^ 4 ≤ (b - 2 * a) ^ 4 * x ∧ Hard (2 ^ x) (2 ^ x ^ A) a b (A * β + x ^ A)

/-- There are three obfuscators for `Code t t`, for all large t, each of size or time 2^O((log t)^A).
(1) The first is a family of circuits. It is perfectly correct and 2^t-secure.
(2) The second is computed by machines and reads a common random string. For all strings but a fraction 2^-t, it is
perfectly correct and 2^t-secure.
(3) The third is computed by machines and has no common random string. It is 2^t-secure and errs on at most a
fraction 2^-t of its coins. -/
def SlowObfuscation (A : Nat) : Prop := ∃ c N,
  let n := fun t : Nat => t.log2 ^ A
  (∀ t ≥ N, ∃ O : Obfuscator t t, O.Fits (2 ^ (c * n t)) ∧ O.Keeps ∧ O.Hides (2 ^ t)) ∧
  (∃ O : (t : Nat) → Setup (2 ^ (c * n t)) t t,
    Runs (N ≤ ·) ([·]) n (fun t => (O t).obf) ∧ Runs (N ≤ ·) ([·]) n (fun t => (O t).eval) ∧
    ∀ t ≥ N, prob (bits _) (fun w => ¬(((O t).fix w).Keeps ∧ ((O t).fix w).Hides (2 ^ t))) ≤ inv t) ∧
  ∃ O : (t : Nat) → Obfuscator t t,
    Runs (N ≤ ·) ([·]) n (fun t => (O t).obf) ∧ Runs (N ≤ ·) ([·]) n (fun t => (O t).eval) ∧
    ∀ t ≥ N, (O t).coins = 2 * 2 ^ (c * n t) ∧ (O t).len = 2 * 2 ^ (c * n t) ∧
      AlmostAlwaysCorrect (O t) (2 ^ t) ∧ (O t).Hides (2 ^ t)

/-- **Standard LPN with a constant noise rate.** There are constants A > 0, A₀ ≤ A, x₀ and a₀ with two properties.

First, there are schemes and obfuscators as in `Objects` for all x ≥ x₀, with n = x^A₀, m = x and the assumption
`At A`. So they have strings of 2^(a₀ x^A₀) bits and run in time 2^O(x^A₀). They do not depend on the rate.

Second, fix any rate a/b < 1/2, and consider LPN in dimension 2^x with 2^(x^A) samples.
(a) If A' > A and it is hard at level x^A' for all large x, then there is polynomial-time encryption at level
(log t)^(a'/b') for every a'/b' < A'/A.
(b) If r > 0 and it is hard at level 2^⌊x/r⌋ for all large x, then the assumption of the first part holds with
β = 2^⌊x/(2r)⌋ for all large x, and the quasi-polynomial obfuscators of `SlowObfuscation A` exist. -/
def ConstantRate : Prop := ∃ A A₀ x₀ a₀, 0 < A ∧ A₀ ≤ A ∧
  Objects (fun x => x₀ ≤ x) (fun x => [x]) a₀ (fun x => x ^ A₀) id (At A) ∧
  ∀ a b, 2 * a < b →
    (∀ A' a' b', A < A' → a' * A < A' * b' → (∃ N, ∀ x ≥ N, Hard (2 ^ x) (2 ^ x ^ A) a b (x ^ A')) →
      Encryption a' b') ∧
    ∀ r, 0 < r → (∃ N, ∀ x ≥ N, Hard (2 ^ x) (2 ^ x ^ A) a b (2 ^ (x / r))) →
      (∃ N, ∀ x ≥ N, At A x (2 ^ (x / (2 * r)))) ∧ SlowObfuscation A

end StandardLpn
