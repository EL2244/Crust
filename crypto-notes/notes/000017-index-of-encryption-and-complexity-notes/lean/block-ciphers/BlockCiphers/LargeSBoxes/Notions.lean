import Mathlib
import BlockCiphers.Definitions.LargeSBoxes
import BlockCiphers.Definitions.SchemeSecurity
import BlockCiphers.SchemeSecurity.Background.Arithmetic.FiniteSpacesOfTables
import BlockCiphers.SchemeSecurity.Background.Circuits.ShamirSecretSharing
import BlockCiphers.SchemeSecurity.Encryption.CompressionInExponentialTime
import Foundations.PolyTime.Search.Field
import Foundations.Prob.Bernoulli
import Foundations.Prob.Bias
import Foundations.Prob.Given
import Foundations.Prob.ParityGap
import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Background.Translation.FullLists

/-! The notions that the reduction passes through, and the statements of its steps. In this folder a word has u bits, so
an S-box has N = 2^u entries. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

/-- Given M random examples, every circuit of size s errs on a fresh input with probability at least 1/l. -/
def HardToPredict {Ω A : Type} [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] (f : Ω → A → F2) (M l s : ℕ) : Prop :=
  ∀ C : ((Fin M → A) × V M) × A → F2, HasCirc C s →
    1 / (l : ℝ) ≤ (unif (Ω × (Fin M → A) × A)).pr fun ω => C ((ω.2.1, fun i => f ω.1 (ω.2.1 i)), ω.2.2) ≠ f ω.1 ω.2.2
/-- f is a sum of 2^z products of K lookups in tables of 2^z entries. The tables depend only on the key, and a circuit of
size c computes the addresses from the input. -/
def IsSumOfProducts {Ω A : Type} [Bits A] (f : Ω → A → F2) (K z c : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (lo : ℕ) (ptr : A → I → Fin K → V lo) (T : Ω → I → Fin K → V lo → F2),
    Fintype.card I ≤ 2 ^ z ∧ lo ≤ z ∧ HasCirc ptr c ∧ ∀ k w, f k w = ∑ i, ∏ a, T k i a (ptr w i a)
/-- Some such sum cannot be predicted from M examples with error below 2^-z. -/
def UnpredictableSumAt (K z M s c : ℕ) : Prop := ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (A : Type) (_ : Bits A) (_ : Finite A) (_ : Nonempty A) (f : Ω → A → F2),
  IsSumOfProducts f K z c ∧ HardToPredict f M (2 ^ z) s
def XorLemmaStep : Prop := ∃ c, ∀ (Ω A I : Type) [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] [Fintype I] (f : Ω → A → F2) (M l ν τ E K K' : ℕ),
  Fintype.card I ≤ M → Fintype.card I ≤ 2 ^ τ → ν ≤ 2 ^ τ → 0 < l → l * (E + τ + 3) ≤ ν → K' + c * (E + τ + 1) ≤ K → HardToPredict f M l (2 ^ K) →
  Pseudorandom (2 ^ K') (1 / 2 ^ E) fun ω : (Fin ν → I → A) × (Fin ν → Ω) => (ω.1, fun i : I => ∑ p, f (ω.2 p) (ω.1 p i))
/-- A table of 2^n bits is pseudorandom, even given a public string, and each bit is a sum of 2^q products of K lookups
at addresses of lo bits that this string determines. -/
def PseudorandomSum (n lo K q s γ : ℕ) (ε : ℝ) : Prop :=
  ∃ (W : Type) (_ : Bits W) (_ : Finite W) (_ : Nonempty W) (Y : Type) (_ : Finite Y) (_ : Nonempty Y)
    (ptr : W → Fin (2 ^ q) → V n → Fin K → V lo) (S : Y → Fin (2 ^ q) → Fin K → V lo → F2),
    HasCirc ptr (2 ^ γ) ∧ (∀ y, HasCirc (fun (w : W) (x : V n) => ∑ i, ∏ a, S y i a (ptr w i x a)) (2 ^ γ)) ∧
    Pseudorandom s ε fun ω : W × Y => (ω.1, fun x : V n => ∑ i, ∏ a, S ω.2 i a (ptr ω.1 i x a))
def PseudorandomSumStep : Prop := ∃ c, ∀ K z n M γ E L L', 0 < K → K ≤ 2 ^ z → z ≤ n → 2 ^ n ≤ M → E + 2 * n + 3 ≤ 2 ^ z → L + c * (E + n + 1) ≤ L' →
  UnpredictableSumAt K z M (2 ^ L') (2 ^ γ) → PseudorandomSum n z K (3 * z) (2 ^ L) (γ + c * (n + 1)) (1 / 2 ^ E)
def ExactCellsStep : Prop := ∀ n lo K q s γ ε ζ, PseudorandomSum n lo K q s γ ε → NoisyParity.Cell n lo K (2 ^ 0) (2 ^ q) ζ s (2 ^ γ) ε
def LookupFormStep : Prop := ∀ n n' lo K κ q γ b L L', n ≤ n' → K ≤ 2 ^ κ → lo + κ ≤ b → q ≤ b → L + γ + 2 * n + 4 ≤ L' →
  PseudorandomSum n' lo K q (2 ^ L') γ (1 / 2 ^ L') → LookupMatrices.HasLookupMatrix n K b b b L

/-! ## Equations: one lookup in the S-box, plus a function Q of the S-box and a public string -/

abbrev SBox (u : ℕ) : Type := V u → V u
/-- For every circuit of size s there is a key that its list of 2^τ candidates misses more often than not. -/
def HardToList {K Ψ X : Type} [Bits K] [Finite Ψ] [Nonempty Ψ] [Bits X] (v : K → Ψ → X) (τ s : ℕ) : Prop :=
  ∀ (L : Type) [Fintype L] (C : X → L → K), Fintype.card L ≤ 2 ^ τ → HasCirc C s → ∃ k, ((unif Ψ).pr fun ψ => ∃ l, C (v k ψ) l = k) < 1 / 2
/-- M equations for the table T. Each shows a word e, a string a and the value T(e) + Q(T, a). -/
def equations {u : ℕ} {A : Type} (Q : SBox u × A → V u) (M : ℕ) (T : SBox u) (w : Fin M → V u × A) : (Fin M → V u × A) × (Fin M → V u) :=
  (w, fun i => T (w i).1 + Q (T, (w i).2))
/-- For some Q whose bits are sums of products, M random equations do not give a list of N³ tables with the solution. -/
def HardEquationsAt (u K z M s c : ℕ) : Prop := ∃ (A : Type) (_ : Bits A) (_ : Finite A) (_ : Nonempty A) (Q : SBox u × A → V u),
  len A ≤ c ∧ HasCirc Q c ∧ (∀ b, IsSumOfProducts (fun T a => Q (T, a) b) K z c) ∧ HardToList (equations Q M) (3 * u) s
def HardKeysStep : Prop := ∀ (K Ψ X : Type) [Bits K] [Fintype K] [Finite Ψ] [Nonempty Ψ] [Bits X] (v : K → Ψ → X) (n t τ s : ℕ),
  Fintype.card K ≤ 2 ^ n → 3 * n + 3 ≤ 2 ^ t → HardToList v (τ + t) (2 ^ t * s) →
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (κ : Ω → K), AnyPredicate.Hid (fun ω : Ω × Ψ => v (κ ω.1) ω.2) (fun ω => κ ω.1) τ s (5 / 8)
/-- The S-box is drawn by κ. From G equations for each word, circuits of size s find a list of N tables that contains it
with probability at most 3/4. -/
def KeyIsHidden {u : ℕ} {Ω A : Type} [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] (κ : Ω → SBox u) (Q : SBox u × A → V u) (G s : ℕ) : Prop :=
  AnyPredicate.Hid (fun ω : Ω × (V u × Fin G → A) => (ω.2, fun r : V u × Fin G => κ ω.1 r.1 + Q (κ ω.1, ω.2 r))) (fun ω => κ ω.1) u s (3 / 4)
def SortEquationsStep : Prop := ∃ c, ∀ (u : ℕ) (Ω A : Type) [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] (κ : Ω → SBox u) (Q : SBox u × A → V u) (G B M s τ : ℕ),
  u ≤ τ → len A ≤ 2 ^ τ → M ≤ 2 ^ τ → G * (2 ^ u * B) ≤ M → 8 * (2 ^ u * G) ≤ 2 ^ B →
  AnyPredicate.Hid (fun ω : Ω × (Fin M → V u × A) => equations Q M (κ ω.1) ω.2) (fun ω => κ ω.1) u (s + 2 ^ (c * τ + c)) (5 / 8) → KeyIsHidden κ Q G s
def UnpredictableBitStep : Prop := ∃ c, ∀ (u : ℕ) (Ω A : Type) [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] (κ : Ω → SBox u) (Q : SBox u × A → V u) (G M l s τ : ℕ),
  0 < u → u ≤ τ → M ≤ 2 ^ τ → M + 1 ≤ G → 8 * (2 ^ u * u) ≤ l → KeyIsHidden κ Q G ((s + 1) * 2 ^ (c * τ + c)) → ∃ b, HardToPredict (fun ω a => Q (κ ω, a) b) M l s
def HintInstanceStep : Prop := ∃ c, ∀ (u : ℕ) (Ω A J : Type) [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] [Fintype J] (κ : Ω → SBox u) (Q : SBox u × A → V u) (G s τ : ℕ),
  u ≤ τ → len A ≤ 2 ^ τ → HasCirc Q (2 ^ τ) → Fintype.card J ≤ 2 ^ τ → 2 * (2 ^ u * u * Fintype.card J) ≤ G →
  KeyIsHidden κ Q G ((s + 1) * 2 ^ (c * τ + c)) → AnyPredicate.Lock (2 ^ u * u) J (2 ^ (c * τ + c)) s
/-- A generator whose seed has an arbitrary distribution. -/
def KeyedGenerator (l N T s : ℕ) (ε : ℝ) : Prop :=
  ∃ (W : Type) (_ : Bits W) (_ : Finite W) (_ : Nonempty W) (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (κ : Ω → V l) (X : W × V l → V N),
    len W ≤ T ∧ HasCirc X T ∧ Pseudorandom s ε fun ω : W × Ω => (ω.1, X (ω.1, κ ω.2))
def KeyedGeneratorStep : Prop := ∃ c, ∀ (u : ℕ) (Ω A : Type) [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] (κ : Ω → SBox u) (Q : SBox u × A → V u) (b : Fin u)
  (M l ν τ y E K K' : ℕ), len A ≤ 2 ^ τ → HasCirc Q (2 ^ τ) → ν ≤ 2 ^ τ → τ ≤ y → 2 ^ y ≤ M → 0 < l → l * (E + y + 3) ≤ ν → K' + c * (E + y + 1) ≤ K →
  HardToPredict (fun ω a => Q (κ ω, a) b) M l (2 ^ K) → KeyedGenerator (ν * (2 ^ u * u)) (2 ^ y) (2 ^ (y + (2 * τ + 1))) (2 ^ K') (1 / 2 ^ E)
def LongStringsStep : Prop := ∀ m g t y κ : ℕ, m ≤ 2 ^ t → t + g + 4 ≤ y → KeyedGenerator m (2 ^ y) (2 ^ (y + g)) (2 ^ (κ + 6 * y)) (1 / 2 ^ (κ + 2 * y)) →
  AnyPredicate.Hard m (2 ^ t) (κ + 3 * y) → ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ)
def UnpredictableSumStep : Prop := ∃ c, ∀ u K z μ μ' γ L L', c ≤ u → 2 * u ≤ z → μ + 3 * u ≤ μ' → μ' ≤ 2 ^ u → L + c * (μ' + γ) ≤ L' →
  HardEquationsAt u K z (2 ^ μ') (2 ^ L') (2 ^ γ) → UnpredictableSumAt K z (2 ^ μ) (2 ^ L) (2 ^ γ)
def HardHintsStep : Prop := ∀ c, ∃ F, 0 < F ∧ ∀ u K z y κ μ, F ≤ u → F * u ≤ y → y + 3 * u ≤ μ → F * (κ + μ) ≤ 2 ^ u →
  HardEquationsAt u K z (2 ^ μ) (2 ^ (F * (κ + μ))) (2 ^ (c * u)) → ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ)

/-! ## The chain

The last word of a message is S⁻¹(tag) plus the tag of the other words. -/

def cbcChain {u R : ℕ} (S : SBox u) (x : Fin R → V u) : V u := Fin.foldl R (fun s i => S (s + x i)) 0
def inverseTable {u : ℕ} (T : SBox u) : SBox u := fun x => ∑ e, if T e = x then e else 0
/-- The tag of a message under the inverse of the given table. -/
def backwardChain (u R : ℕ) (p : SBox u × (Fin R → V u)) : V u := cbcChain (inverseTable p.1) p.2
/-- From M random messages and their tags, circuits of size s fail to find a permutation with the same tags. -/
def HardToFit (u R M s : ℕ) : Prop := ∀ C : (Fin M → Fin R → V u) × (Fin M → V u) → SBox u, HasCirc C s → ∃ S : SBox u, Function.Injective S ∧
  ((unif (Fin M → Fin R → V u)).pr fun x => Function.Injective (C (x, fun i => cbcChain S (x i))) ∧ ∀ i, cbcChain (C (x, fun i => cbcChain S (x i))) (x i) = cbcChain S (x i)) < 1 / 2
def CircuitSizeStep : Prop := ∃ c, ∀ u R τ, u ≤ τ → R ≤ 2 ^ τ →
  HasCirc (fun p : SBox u × (Fin R → V u) => cbcChain p.1 p.2) (2 ^ (c * τ + c)) ∧ HasCirc (inverseTable (u := u)) (2 ^ (c * τ + c)) ∧ HasCirc (backwardChain u R) (2 ^ (c * τ + c))
def BackwardStep : Prop := ∃ c, ∀ u R M s τ, u ≤ τ → R ≤ 2 ^ τ → M ≤ 2 ^ τ → HardToFit u (R + 1) M (s + 2 ^ (c * τ + c)) → HardToList (equations (backwardChain u R) M) (3 * u) s
def CutChainStep : Prop := ∀ u R K (b : Fin u), 0 < K → R ≤ K * K → IsSumOfProducts (fun (S : SBox u) (a : Fin R → V u) => cbcChain S a b) K (K * u) 0

/-! ## At all large lengths

`L u j` says that size 2^j is allowed at word length u. -/

def UnpredictableSums (K ρ c : ℕ) (L : ℕ → ℕ → Prop) : Prop := ∃ N, ∀ z ≥ N, ∀ j, L z j → UnpredictableSumAt K z (2 ^ (ρ * z)) (2 ^ j) (2 ^ (c * z))
def HardEquations (K t ρ c : ℕ) (L : ℕ → ℕ → Prop) : Prop := ∃ N, ∀ u ≥ N, ∀ j, L u j → HardEquationsAt u K (t * u) (2 ^ (ρ * u)) (2 ^ j) (2 ^ (c * u))
def AssumptionStep : Prop := ∀ R ρ L, KeyRecoveryIsHard R ρ L → ∃ N, ∀ u ≥ N, ∀ j, L u j → HardToFit u R (2 ^ (ρ * u)) (2 ^ j)

theorem pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h

theorem IsSumOfProducts.mono {Ω A : Type} [Bits A] {f : Ω → A → F2} {K z z' c c' : ℕ} (h : IsSumOfProducts f K z c) (hz : z ≤ z') (hc : c ≤ c') : IsSumOfProducts f K z' c' :=
  let ⟨I, i, lo, ptr, T, a1, a2, a3, a4⟩ := h
  ⟨I, i, lo, ptr, T, a1.trans (Nat.pow_le_pow_right two_pos hz), a2.trans hz, a3.mono hc, a4⟩
theorem IsSumOfProducts.key {Ω Ω' A : Type} [Bits A] {f : Ω → A → F2} {K z c : ℕ} (h : IsSumOfProducts f K z c) (κ : Ω' → Ω) : IsSumOfProducts (fun ω => f (κ ω)) K z c :=
  let ⟨I, i, lo, ptr, T, a1, a2, a3, a4⟩ := h
  ⟨I, i, lo, ptr, fun ω => T (κ ω), a1, a2, a3, fun k => a4 (κ k)⟩
theorem UnpredictableSumAt.mono {K z M s s' c c' : ℕ} (h : UnpredictableSumAt K z M s c) (hs : s' ≤ s) (hc : c ≤ c') : UnpredictableSumAt K z M s' c' :=
  let ⟨Ω, i1, i2, A, i3, i4, i5, f, a1, a2⟩ := h
  ⟨Ω, i1, i2, A, i3, i4, i5, f, a1.mono le_rfl hc, fun C hC => a2 C (hC.mono hs)⟩
theorem HardEquationsAt.mono {u K z z' M s s' c c' : ℕ} (h : HardEquationsAt u K z M s c) (hz : z ≤ z') (hs : s' ≤ s) (hc : c ≤ c') : HardEquationsAt u K z' M s' c' :=
  let ⟨A, i1, i2, i3, Q, a1, a2, a3, a4⟩ := h
  ⟨A, i1, i2, i3, Q, a1.trans hc, a2.mono hc, fun b => (a3 b).mono hz hc, fun L _ C hL hC => a4 L C hL (hC.mono hs)⟩

end BlockCiphers.LargeSBoxes
