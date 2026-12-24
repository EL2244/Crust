import ThreeXors.Compression
import ThreeXors.GeneralTheorem.Parameters.EncryptionFromTwoScales
import ThreeXors.GeneralTheorem.Parameters.ObfuscationFromTwoScales

/-! # From compression to public keys

Section 14. Compression gives an obfuscator that is smaller than the truth table. Applied recursively, this gives
encodings of tree programs that hide one path. Obfuscation follows by changing one path at a time, and encryption by
publishing a chain of encoded programs. Only compression and a pseudorandom generator are used; Goldreich's function
plays no part. The paper cites all but the first step from note 000033 (Section 14.4), and here they are proved.

The folders are `CompressingObfuscator`, `PathHiding`, `Obfuscation`, `KeyEncapsulation` and `Encryption`, in this
order. `CircuitFamilies` takes the steps to obfuscation again with circuits in place of algorithms, which gives the
perfectly correct obfuscators of Theorems 11.1(b) and 11.2(b).

The statements carry running times along. An index a : α fixes all parameters, and `e a` is its code. `PTime e f` says
that f a is computed from this code in polynomial time, and `PBound e f` that it is polynomially bounded. There are two
codes: polynomial in `e` allows reading whole tables, and polynomial in `small` is much less. A name with a leading U,
such as `UObf`, says that a family of objects is computed in polynomial time. -/
open scoped Classical

set_option synthInstance.maxSize 4096
namespace PublicKeys
open Pke Pke.Keys Pke.Path Pke.IndependentFactors Unif

/-! ## An obfuscator that is smaller than the truth table

Sections 14.2 and 14.3. An obfuscator `O : Obf l s r b` is for circuits with l inputs and s gates. `UObf e O M` says
that it has a circuit of size at most M, written in polynomial time, so it is compressing if M is well below 2^l. We get
one by compressing the bits of local encodings of all entries of the truth table (Proposition 14.6,
`exists_ptime_compressing_obfuscator`), and then remove its error (Lemma 14.7, `UObf.exists_perfect`).

## Hiding one path of a tree -/

/-- **Path-hiding encodings** (a form of Theorem 14.10). Let G be a generator and P a tree program of depth d. There is
a polynomial c such that every perfectly correct obfuscator for c gates that is c times smaller than its truth table
gives an encoding B of P. It is read without error, and it is path hiding (`Hiding`) with a polynomial loss X.
`PathHiding/NodeProgramAndEncoding` explains the construction. -/
theorem path_hiding {α : Type} {small : α → Unif.Tree} {l n d : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}
    {St Out : α → Type} [∀ a, Bits (St a)] [∀ a, Coded (St a)] [∀ a, Coded (Idx (St a))] [∀ a, AddCommGroup (St a)]
    [∀ a, LinearBits (St a)] [∀ a, Bits (Out a)] [∀ a, Coded (Out a)] [∀ a, Coded (Idx (Out a))]
    [∀ a, AddCommGroup (Out a)] [∀ a, LinearBits (Out a)] {P : ∀ a, Program (St a) (Out a)}
    (hl : PTime small l) (hn : PTime small n) (hG : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2)
    (hSt : PSpace small St) (hOut : PSpace small Out) (hd : PTime small d) (hP : Program.Computed small P) :
    ∃ c, PBound small c ∧ ∀ {α' : Type} {e : α' → Unif.Tree} (φ : α' → α) (_ : PTree e fun a => small (φ a))
      (_ : PBound e fun a => 2 ^ l (φ a)) {s r b M : α' → ℕ} {O : ∀ a, Obf (l (φ a)) (s a) (r a) (b a)}
      (_ : UObf e O M),
      ∃ (r' b' : α' → ℕ) (B : ∀ a, Encoding (St (φ a)) (Out (φ a)) (V (r' a)) (V (b' a)) (d (φ a))),
        PTime e r' ∧ PTime e b' ∧ Encoding.Computed e B ∧ ∃ X, PBound e X ∧
        ∀ a, c (φ a) ≤ s a → c (φ a) * M a ≤ 2 ^ l (φ a) → (O a).Errs 0 →
          (B a).Correct (P (φ a)) 0 ∧
          ∀ S S' ε, Pseudorandom S ε (G (φ a)) → (O a).Hides S ε → (S' + 1) * X a ≤ S →
            (B a).Hiding (P (φ a)) S' (X a * ε) :=
  exists_ptime_path_hiding_encoding hl hn hG hSt hOut hd hP

open Pke.Obf in
/-- **Obfuscation, one path at a time** (the security claim of Proposition 14.11; correctness is `ofEnc_errs`). The threshold program runs c' on the inputs below a
threshold and c on the others, and `plain c 0` is its state that runs c everywhere. Moving the threshold changes one
path, so 2^d steps lead from c to c'. This factor is the only reason why obfuscation needs subexponential hardness. -/
theorem obfuscation_from_path_hiding {Circuit Out Coins Enc : Type} [Zero Circuit] [Finite Coins] [Nonempty Coins]
    [Bits Enc] {d S : ℕ} {ε : ℝ} {run : Circuit → V d → Out} {B : Encoding (Threshold Circuit d) Out Coins Enc d}
    (hides : B.Hiding (Threshold.program run) S ε) {c c' : Circuit} (same_function : run c = run c') :
    law (B.enc (Threshold.plain c 0)) ≈[S, 2 ^ d * ε] law (B.enc (Threshold.plain c' 0)) :=
  Threshold.indist_plain hides same_function

/-! ## The encryption scheme

The scheme at the end of Section 14.4, with other details. `chain : Parts` holds the generators of a tree pseudorandom
function with keys of n bits, and the encodings of the programs Start (`head`) and Step (`link`). The sender's secret
has ρ + 1 bits, and each step replaces one of them by a block of s bits. `chain.kem` is the resulting key
encapsulation. -/
section Chain
variable {n ρ s : ℕ} {Key R₀ E₀ R₁ E₁ : Type} [AddCommGroup Key] [Finite Key] [Bits Key] [LinearBits Key]
  [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁] [Bits E₀] [Bits E₁] {chain : Parts n ρ s Key R₀ E₀ R₁ E₁}

/-- **The encapsulation is correct**, unless an encoding errs or the hidden branch of Start is taken. -/
theorem encapsulation_is_correct {δ : ℝ} (encodings : chain.Correct δ) : chain.kem.Correct ((ρ + 2) * δ + 1 / 2 ^ n) :=
  Parts.kem_correct encodings

/-- **The encapsulation is secure** if the functions are pseudorandom and each encoding can be simulated from a co-path
(`chain.Secure`). The sender's secret must be long enough to extract n bits within distance η of uniform. The session
key then looks uniform, even with decapsulation of all strings that have another tag than the ciphertext. -/
theorem encapsulation_is_secure {S S' c : ℕ} {ε δ η : ℝ} (secure : chain.Secure S ε) (encodings : chain.Correct δ)
    (circuits : chain.Small c) (hs : 0 < s) (size : S' * (c + 1) + 2 * c ≤ S) (hη : 0 ≤ η)
    (long_secret : (2 : ℝ) ^ n ≤ 4 * η ^ 2 * 2 ^ (ρ + 1)) :
    chain.kem.Secure S' ((4 * ρ + 12) * ε + 2 * (ρ + 2) * δ + 2 / 2 ^ n + 2 * (ρ + 2) / 2 ^ s + η) :=
  Parts.kem_secure secure encodings circuits hs size hη long_secret

end Chain

/-! ## The whole section

Theorems 14.2 and 14.3 for any compression scheme and generator are `exists_encryption_of_compression` and
`obfuscation_of_compression_scheme`. Here they are applied with the parameters of Section 29.4. `AtTwoScales` says that one public random string gives
compression for long tables and a generator with a much shorter seed, and that both are secure if there are pads, a
shallow weak pseudorandom function and a hard hint problem. `ThreeObjectsGive C` says that under the same hypotheses a
polynomial-time family satisfies C. Here pads stand in for the lookup matrix, which enters only through
`Pads.lookup_matrix_gives_pads`. -/
open Pke.Schemes

/-- Compression and a generator give encryption, as in Theorem 29.11(a). A one-time authenticator, taken from the
session key, makes the encryption secure against chosen ciphertexts. -/
theorem encryption_from_compression : AtTwoScales → ThreeObjectsGive CcaAt :=
  engineCca

/-- Compression and a generator give obfuscation, as in Theorem 29.11(b), with a loss 2^t for t inputs. -/
theorem obfuscation_from_compression : AtTwoScales → ThreeObjectsGive ObfuscatorAt :=
  engineObf

end PublicKeys
