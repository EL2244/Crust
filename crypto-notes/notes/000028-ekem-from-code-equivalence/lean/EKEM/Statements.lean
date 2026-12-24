import EKEM.Definitions.Assumption
import EKEM.Definitions.KEM

/-! # What is proved

The definitions are best read in this order: `Strings`, `Programs` and `Security` for the model, `Codes` and
`Assumption` for the problem, and `Scheme`, `Encodings` and `KEM` for eKEM itself. -/

noncomputable section
namespace EKEM

/-! ## The scheme works -/

/-- **Sizes.** A public key has 26 764 026 bytes and a ciphertext has 10 248 940. -/
def Sizes : Prop :=
  (∀ H seed g sk, keyGenWith H seed g = some sk → sk.pk.encode.length = 8 * 26764026) ∧
    ∀ H pk K ct key, encapsWith H pk K = some (ct, key) → ct.length = 8 * 10248940 ∧ key.length = 8 * 64

/-- **Theorem 10.1.** Except with probability 2⁻³⁷⁰, nothing aborts and decapsulation returns the encapsulated key. -/
def Correctness : Prop := 1 - 1 / 2 ^ 370 ≤ eKEM.success

/-- One classical program of 2⁶⁰ steps computes `f H x` from the description of `x`, for every hash function `H` and
every valid `x`. -/
def Fast {α : Type} (valid : α → Prop) (describe : α → List Bool) (f : Hash → α → Option (List Bool)) : Prop :=
  ∃ A : Program Empty, A.IsClassical ∧ A.CostsAtMost solverSteps (2 ^ 60) ∧
    ∀ H x, valid x → A.prob H (describe x) {flagged (f H x)} = 1

/-- A secret key is stored as the public key and the matrix of `a`. -/
def SecretKey.encode (sk : SecretKey) : List Bool :=
  let basis : List Block := .ofFn (fun i => (Pi.single i 1, 0)) ++ .ofFn fun i => (0, Pi.single i 1)
  sk.pk.encode ++ encodeSymbols (basis.flatMap fun y => .ofFn (sk.a y).1 ++ .ofFn (sk.a y).2)

/-- **The three algorithms are efficient.** The definitions describe their results as solutions of equations, and this
says that a program can find them. The bound is generous. The random choices (a seed, a mask and a message) are
inputs. -/
def Efficiency : Prop :=
  Fast (fun (seed, _) => seed.length = 512) (fun (seed, g) => seed ++ describeMask g)
    (fun H ((seed, g) : List Bool × Mask n) => (keyGenWith H seed g).map SecretKey.encode) ∧
  Fast (fun (pk, _) => pk.length = 8 * 26764026) (fun (pk, K) => pk ++ encodeMessage K)
    (fun H ((pk, K) : List Bool × Message) => (encapsWith H pk K).map fun (ct, key) => ct ++ key) ∧
  Fast (fun (sk, ct) => sk.Valid ∧ ct.length = 8 * 10248940) (fun (sk, ct) => sk.encode ++ ct)
    (fun H ((sk, ct) : SecretKey × List Bool) => decaps H sk ct)

/-! ## The scheme is secure -/

/-- **Theorem 4.2(a).** If the problem takes a quantum computer 2³⁵⁰ steps, then eKEM has 128 bits of chosen-ciphertext
security against quantum attackers. -/
def QuantumSecurity : Prop := Assumption .quantum 350 → eKEM.Secure .quantum 128

/-- **Theorem 4.2(b).** The same for classical computers, with 2²⁶² steps. -/
def ClassicalSecurity : Prop := Assumption .classical 262 → eKEM.Secure .classical 128

/-- The factor in the reduction's number of repetitions: `68 r (n + 1)`, or about 2 ^ 31.3. -/
def N₀ : ℕ := 68 * 3076 * 12629

/-- The steps in which the reduction answers a query: `500 R³`, or about 2 ^ 48.6. This is twice the paper's. -/
def T₀ : ℕ := 500 * 9514 ^ 3

/-- The prices that count the queries, and those in superposition. -/
def queries : Operation → ℕ
  | .query .. => 1
  | _ => 0

@[inherit_doc queries] def superposedQueries : Operation → ℕ
  | .query true .. => 1
  | _ => 0

/-- **Theorem 11.2.** The bound for every exponent `P`, and for an attacker of `T` steps with `Q` queries, of which `q`
are in superposition. As everywhere, the lines of the program are counted along with their executions. The reduction
runs the attacker `m` times on the same keys. It numbers its oracles in 1024 bits, which is why `P` is bounded. -/
def GeneralBound : Prop :=
  ∀ (c : Computer) (P : ℕ), P ≤ 1000 → Assumption c P →
  ∀ (A : Program Query) (U T Q q : ℕ), c.Runs A → A.QueriesFit maxQuery → U ≤ 2 ^ 32 →
    A.CostsAtMost (fun _ => 1) T → A.CostsAtMost queries Q → A.CostsAtMost superposedQueries q →
  ∀ (m : ℕ) (δ : ℝ), 1 ≤ m → 0 < δ → δ ≤ 1 / 2 ^ 10 →
    1 / 2 ^ 181 ≤ δ ^ 2 → m * Q ^ 2 / 2 ^ 461 ≤ δ ^ 2 → N₀ * (m * (T + Q * T₀) + U * T₀ + 2 ^ 59) / 2 ^ P ≤ δ ^ 2 →
    eKEM.advantage A U ≤ U * δ ^ 2 + 2 * δ * √(q * U / m) + Q / 2 ^ 166 + 1 / 2 ^ 190

end EKEM
