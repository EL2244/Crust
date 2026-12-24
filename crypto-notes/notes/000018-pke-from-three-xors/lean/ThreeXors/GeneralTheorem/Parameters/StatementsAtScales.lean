import ThreeXors.Background.Garbling.NetsFromCircuits
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import Foundations.Circuit.OnBits
import Foundations.Prob.Characters
import Foundations.Prob.Pairwise

/-! # The steps of the general construction, as the main theorem uses it

This file states the steps, which follow Sections 29.3 and 29.4 with a tree of other sizes. The three objects are pads,
a shallow weak pseudorandom function and a hard hint problem. They give an encoding and a generator at one scale
(`AtOneScale`), then an encoding at a large scale with a generator at a small one (`AtTwoScales`), and then encryption
schemes and obfuscators at each scale (`ThreeObjectsGive`).

Every object comes as a family over indices `a`, and the algorithms see only a code `e a` of the index. So `PTime e f`
says that one algorithm computes `f a` in time polynomial in the size of `e a`, and a name with a leading `U` says the
same of all parts of an object. The code `ext e ..` also contains an argument, and `sub e Q` restricts the family to the
indices that pass the test Q. So in the statements below, x is an index `x.1.1` together with a public string that
passes the test. Security at level L means size 2^L and advantage `lv L`, which is 2^-L. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Filter Notions Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Pke.LookupMatrices Unif

/-- A public string of w bits passes a test Q, except with probability 2^-J. It then gives a noisy encoding X of cell
programs (Section 13) on at most n coordinates, computable in polynomial time. The encoding has bias 2^-p, it compresses
by a factor 2^ℓ, and if `ok` holds it is secure at level L. -/
def HasNoisyEncoding {α : Type} (e : α → Unif.Tree) (n p ℓ J L : α → ℕ) (ok : α → Prop) : Prop :=
  ∃ (w : α → ℕ) (Q : (Σ a, V (w a)) → Prop) (n₁ n₂ d σ : {x // Q x} → ℕ) (Ω K K' A R : Spaces {x // Q x})
    (X : ∀ x, SeededTables (V (n₁ x)) (V (n₂ x)) (Ω.1 x) (K.1 x) (K'.1 x) (A.1 x) (R.1 x) (d x)),
    PTime e w ∧ PTime e (fun a => 2 ^ p a) ∧ PDec (ext e fun a => V (w a)) Q ∧
    UTables (sub (ext e fun a => V (w a)) Q) X σ ∧
    (∀ a, Rare (J a) fun y : V (w a) => ¬Q ⟨a, y⟩) ∧
    ∀ x : {x // Q x}, n₁ x + n₂ x ≤ n x.1.1 ∧
      (X x).Correct (2 ^ p x.1.1) (1 / 2 ^ p x.1.1) ∧ 0 < σ x ∧
      σ x * (len (Cellwise (V (n₁ x)) (V (n₂ x)) (Ω.1 x)) + len (R.1 x) + d x) * 2 ^ ℓ x.1.1 ≤ 2 ^ (n₁ x + n₂ x) ∧
      (ok x.1.1 → (X x).Secure (2 ^ L x.1.1) (lv (L x.1.1)))

/-- A public string of w bits passes a test Q, except with probability 2^-J. It then gives a generator G that stretches
N bits by one bit, with branching programs that can be written in polynomial time. If `ok` holds, G is pseudorandom at
level L. -/
def HasGenerator {α : Type} (e : α → Unif.Tree) (J L : α → ℕ) (ok : α → Prop) : Prop :=
  ∃ (w : α → ℕ) (Q : (Σ a, V (w a)) → Prop) (N c : {x // Q x} → ℕ) (G : ∀ x, V (N x) → V (N x) × F2),
    PTime e w ∧ PDec (ext e fun a => V (w a)) Q ∧ UStep (sub (ext e fun a => V (w a)) Q) G c ∧
    (∀ a, Rare (J a) fun y : V (w a) => ¬Q ⟨a, y⟩) ∧
    ∀ x : {x // Q x}, ok x.1.1 → Pseudorandom (2 ^ L x.1.1) (lv (L x.1.1)) (G x)

/-- What the algorithms are given at one scale: the constants `par`, the scale z, the exponent J of the failure
probability, and the length 2^n of a table. Numbers are coded in unary, so the algorithms have time polynomial in
2^n. -/
def code {α : Type} (par : α → Unif.Tree) (z J n : α → ℕ) (a : α) : Unif.Tree :=
  .node (par a) (Coded.enc (z a, J a, 2 ^ n a))

/-- **One scale,** a form of Proposition 29.10. The three objects at level F L give an encoding and a generator that are
secure at level L, on n = ω^E z coordinates with ω = 2^j. A single family serves every j, so the exponents of its
running time are fixed before j. For large j, the exponent ℓ = Λ z of the saving exceeds any given multiple `kk` of the
exponent p = P z of the bias. -/
def AtOneScale : Prop :=
  ∃ E, 0 < E ∧ ∃ (α : Type) (par : α → Unif.Tree) (z J n p ℓ L : α → ℕ) (ok : α → Prop),
    HasNoisyEncoding (code par z J n) n p ℓ J L ok ∧ HasGenerator (code par z J n) J L ok ∧
    ∀ kk x : ℕ, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j →
    ∃ (π : Unif.Tree) (P Λ Y K F z₀ : ℕ), 0 < Y ∧ kk * (P + 1) ≤ Λ ∧
    ∀ z' ≥ z₀, ∀ J' L', ∃ a,
      par a = π ∧ z a = z' ∧ J a = J' ∧ n a = 2 ^ (E * j) * z' ∧ p a = P * z' ∧ ℓ a = Λ * z' ∧ L a = L' ∧
      (J' ≤ 2 ^ z' → K * z' ≤ L' → HasPads (2 ^ (E * j) * z') g (2 ^ j * z') (F * L') →
        HasWeakPrf (2 ^ (E * j) * z') (x * (j + 1) * z') (x * (j + 1)) (F * L') → HintHardAt (Y * z') (F * L') → ok a)

/-- Pads, a shallow weak pseudorandom function and a hard hint problem exist at level f (β + m), at every scale z from m
to C m. This takes the place of the hypothesis H* in Theorem 29.11. At the scale z there are 2^(E j) z coordinates, the
function has depth at most x (j + 1), and the hint problem has 2^(Y z) hidden bits. -/
def ThreeObjectsAt (E x j g C Y f m β : ℕ) : Prop :=
  ∀ z, m ≤ z → z ≤ C * m →
    HasPads (2 ^ (E * j) * z) g (2 ^ j * z) (f * (β + m)) ∧
    (∃ D ≤ x * (j + 1), HasWeakPrf (2 ^ (E * j) * z) (x * (j + 1) * z) D (f * (β + m))) ∧
    HintHardAt (Y * z) (f * (β + m))

/-- One public random string of w bits gives a noisy encoding X for long tables and a generator G on short ones, if it
passes the test Q. The four groups of conditions say the following.
1. Running time: the test and X take time polynomial in the length of a table, and G in the short code `small`.
2. All strings but a fraction 2^-J pass the test.
3. X is correct, with bias 2^-p, and it compresses: the cost σ of one entry, times the lengths of its inputs plus the
   dimension d, is at most 2^-ℓ times the number of entries. If `ok` holds, then X and G are secure at level L.
4. The constants can be chosen so that, for the index φ m, the saving 2^ℓ exceeds any fixed power of the short code, and
   `ok` follows from pads, a weak pseudorandom function and a hard hint problem. -/
def AtTwoScales : Prop := ∃ E, 0 < E ∧ ∃ (γ : Type) (e : γ → Unif.Tree) (n p ℓ J L w : γ → ℕ) (ok : γ → Prop)
  (Q : (Σ a, V (w a)) → Prop) (n₁ n₂ d σ N c : {x // Q x} → ℕ) (Ω K K' A R : Spaces {x // Q x})
  (X : ∀ x, SeededTables (V (n₁ x)) (V (n₂ x)) (Ω.1 x) (K.1 x) (K'.1 x) (A.1 x) (R.1 x) (d x))
  (G : ∀ x, V (N x) → V (N x) × F2) (small : {x // Q x} → Unif.Tree) (k : ℕ),
  -- 1. Running time.
  (PTime e w ∧ PTime e (fun a => 2 ^ n a) ∧ PDec (ext e fun a => V (w a)) Q ∧
    UTables (sub (ext e fun a => V (w a)) Q) X σ ∧
    PTree (sub (ext e fun a => V (w a)) Q) small ∧ PTime small n₁ ∧ PTime small n₂ ∧ PTime small (fun x => n x.1.1) ∧
    PTime small (fun x => 2 ^ p x.1.1) ∧ PTime small (fun x => J x.1.1) ∧ UStep small G c) ∧
  -- 2. The test.
  (∀ a, Rare (J a) fun y : V (w a) => ¬Q ⟨a, y⟩) ∧
  -- 3. Correctness, compression and security.
  (∀ x : {x // Q x}, (X x).Correct (2 ^ p x.1.1) (1 / 2 ^ p x.1.1) ∧ 0 < σ x ∧
    σ x * (len (Cellwise (V (n₁ x)) (V (n₂ x)) (Ω.1 x)) + len (R.1 x) + d x) * 2 ^ ℓ x.1.1 ≤ 2 ^ (n₁ x + n₂ x) ∧
    (ok x.1.1 → (X x).Secure (2 ^ L x.1.1) (lv (L x.1.1)) ∧ Pseudorandom (2 ^ L x.1.1) (lv (L x.1.1)) (G x))) ∧
  -- 4. The constants.
  ∀ kk x : ℕ, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j → ∃ (C Y f m₀ : ℕ) (φ : ℕ → γ), 0 < C ∧ 0 < Y ∧
    PTree (budget id) (fun m => e (φ m)) ∧
    ∀ m ≥ m₀, 2 ^ m + 8 ≤ J (φ m) ∧ m ≤ n (φ m) ∧
      (∀ y : V (w (φ m)), (ext e (fun a => V (w a)) ⟨φ m, y⟩).size + 2 ^ (m + 3) ≤ 2 ^ (k * n (φ m))) ∧
      (∀ y (h : Q ⟨φ m, y⟩), ((small ⟨⟨φ m, y⟩, h⟩).size + 2 ^ (m + 3)) ^ kk ≤ 2 ^ ℓ (φ m)) ∧
      ∀ β ≤ 2 ^ m, ThreeObjectsAt E x j g C Y f m β → ok (φ m) ∧ kk * (β + n (φ m)) ≤ L (φ m)

/-- A family of obfuscators that read a common random string of w bits runs in polynomial time. The circuits have l
inputs and s gates, the coins have r bits, and the obfuscated programs have b bits. -/
structure UPub {α : Type} (e : α → Unif.Tree) {l s w r b : α → ℕ}
    (O : ∀ a, V (w a) → Obf (l a) (s a) (r a) (b a)) : Prop where
  inputs : PTime e l
  gates : PTime e s
  pub : PTime e w
  coins : PTime e r
  text : PTime e b
  obf : PTime (ext e fun a => V (w a) × V (4 * (l a + s a + s a) ^ 2) × V (r a)) fun q => (O q.1 q.2.1).obf q.2.2
  eval : PTime (ext e fun a => V (w a) × V (b a) × V (l a)) fun q => (O q.1 q.2.1).eval q.2.2

/-- All common random strings but a fraction η give an obfuscator that is perfectly correct and (S, ε)-secure. -/
def Good {l s w r b : ℕ} (O : V w → Obf l s r b) (S : ℕ) (ε η : ℝ) : Prop :=
  ((unif (V w)).pr fun y => ¬((O y).Errs 0 ∧ (O y).Hides S ε)) ≤ η

/-- Some polynomial-time family of obfuscators with a common random string, for l inputs and s gates, has the property
P. -/
def ExistsUPub {α : Type} (e : α → Unif.Tree) (l s : α → ℕ)
    (P : ∀ a, ∀ {w r b : ℕ}, (V w → Obf (l a) (s a) r b) → Prop) : Prop :=
  ∃ (w r b : α → ℕ) (O : ∀ a, V (w a) → Obf (l a) (s a) (r a) (b a)), UPub e O ∧ ∀ a, P a (O a)

/-- Obfuscators with a common random string, one for each scale m and each number t of inputs and of gates, that run in
time polynomial in 2^m and t. -/
structure ObfuscatorFamily : Type where
  /-- The lengths of common random strings, coins and obfuscated programs. -/
  (w r b : ℕ × ℕ → ℕ)
  O : ∀ a : ℕ × ℕ, V (w a) → Obf a.2 a.2 (r a) (b a)
  time : UPub (fun a : ℕ × ℕ => Unif.Tree.node (budget id a.1) (Coded.enc a.2)) O

/-- The conclusion of Theorem 29.11(b) at the scale m. For t ≤ 2^m, all common random strings but a fraction 2^(-2^m)
give a perfectly correct obfuscator that is secure against size 2^β with advantage 2^(t - β). -/
def ObfuscatorAt (F : ObfuscatorFamily) (m β : ℕ) : Prop :=
  ∀ t ≤ 2 ^ m, Good (F.O (m, t)) (2 ^ β) (2 ^ t * lv β) (lv (2 ^ m))

/-- Bit encryption schemes, one for each scale m, that run in time polynomial in 2^m. -/
structure CcaFamily : Type where
  /-- The lengths of secret keys, public keys, coins and ciphertexts. -/
  (ω k r c : ℕ → ℕ)
  E : ∀ m, Cca.System (V (ω m)) (V (k m)) (V (r m)) F2 (V (c m))
  time : UCca (budget id) E

/-- At the scale m, all keys but a fraction 2^-β are correct, and the scheme is secure against chosen-ciphertext attacks
at level β. -/
def CcaAt (F : CcaFamily) (m β : ℕ) : Prop := (F.E m).Correct (lv β) ∧ (F.E m).Secure (2 ^ β) (lv β)

/-- **The general construction,** a form of Theorem 29.11 for fixed constants. There is a family c, chosen before the
scale m and the level β, such that the three objects give `Concl c m β`. The conclusion will be `ObfuscatorAt` or
`CcaAt`. -/
def ThreeObjectsGive {κ : Type} (Concl : κ → ℕ → ℕ → Prop) : Prop :=
  ∃ E, 0 < E ∧ ∀ x, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j →
    ∃ (C Y : ℕ) (c : κ) (f m₀ : ℕ), 0 < C ∧ 0 < Y ∧
      ∀ m ≥ m₀, ∀ β ≤ 2 ^ m, ThreeObjectsAt E x j g C Y f m β → Concl c m β

end Pke.Schemes

namespace Schemes
open ThreeXors CircuitObfuscation

/-! ## From scales to security parameters

The conclusions are first proved with a surplus: a higher security, and bounds on the sizes of circuits. -/

/-- Theorem 11.2(c), on obfuscators with a common random string, with two additions: security 2^(4t) in place of 2^t,
and circuits of polynomial size as well as machines. -/
def StrongObfuscatorWithSetupExists : Prop := ∃ (U : (t : Nat) → ObfuscatorWithSetup t) (a N : Nat),
  PolyTime _ _ (fun t => (U t).obf) ∧ PolyTime _ _ (fun t => (U t).eval) ∧
  ∀ t ≥ N, (∀ w, ((U t).fix w).Fits (t ^ a)) ∧
    prob (bits (U t).pub) (fun w => ¬(((U t).fix w).Keeps ∧ ((U t).fix w).Hides (2 ^ (4 * t)))) ≤
      1 / ((2 ^ t : Nat) : Rat)

/-- Theorem 11.2(d), on obfuscators in the plain model, with the same two additions. -/
def StrongObfuscatorExists : Prop := ∃ (O : (t : Nat) → Obfuscator t t) (a N : Nat),
  PolyTime _ _ (fun t => (O t).obf) ∧ PolyTime _ _ (fun t => (O t).eval) ∧
  ∀ t ≥ N, (O t).Fits (t ^ a) ∧ AlmostAlwaysCorrect (O t) (2 ^ t) ∧ (O t).Hides (2 ^ (4 * t))

/-- There is a polynomial-time scheme that, for every j and all large t, is `S j t`-secure against chosen-ciphertext
attacks. In addition, key generation and encryption have circuits of polynomial size. -/
def StrongEncryptionExists (S : Nat → Nat → Nat) : Prop := ∃ (E : Nat → Scheme) (a : Nat),
  PolyTime _ _ (fun t => (E t).key) ∧ PolyTime _ _ (fun t => (E t).enc) ∧ PolyTime _ _ (fun t => (E t).dec) ∧
  ∀ j, ∃ N, ∀ t ≥ N,
    CircuitObfuscation.Size (E t).key (t ^ a) ∧ CircuitObfuscation.Size (E t).enc (t ^ a) ∧ (E t).CCA (S j t)

/-- From scales to security parameters, as in Proposition 29.12(b). A family of obfuscators that is secure at a
subexponential level 2^(m/s) gives polynomial-time obfuscators with and without a common random string. -/
def FamilyGivesObfuscators : Prop := ∀ (F : Pke.Schemes.ObfuscatorFamily) (s N : Nat), 0 < s →
  (∀ m ≥ N, Pke.Schemes.ObfuscatorAt F m (2 ^ (m / s))) → StrongObfuscatorWithSetupExists ∧ StrongObfuscatorExists

/-- From scales to security parameters, as in Proposition 29.12. A family of schemes that is secure at every level j m
gives encryption secure against every polynomial size. One that is secure at a level 2^(m/s) gives encryption secure
against size 2^(4t). -/
def FamilyGivesEncryption : Prop := ∀ F : Pke.Schemes.CcaFamily,
  ((∀ j, ∃ N, ∀ m ≥ N, Pke.Schemes.CcaAt F m (j * m)) → StrongEncryptionExists fun j t => t ^ j) ∧
  ∀ s N, 0 < s → (∀ m ≥ N, Pke.Schemes.CcaAt F m (2 ^ (m / s))) → StrongEncryptionExists fun _ t => 2 ^ (4 * t)

end Schemes
