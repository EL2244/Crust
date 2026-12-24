import WhiteBox.Definitions.Cipher
import WhiteBox.Definitions.Settings

/-! # White-box generators and compilers (Section 4.2) -/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

/-- **Definition 4.2,** at one security parameter. From its coins, a generator computes a key and a public string `W`, which
describes the round permutations, their inverses and the program. It may hold more, such as a program for decryption.

The coins are cut into three parts, of which the middle one has the shape of a key. The cut matters only for compilers: a
generator may use its coins as it likes. -/
structure Generator (p : Params) where
  (r₀ r₁ length : ℕ)
  key : Str r₀ × Key p × Str r₁ → Key p
  pub : Str r₀ × Key p × Str r₁ → Str length
  (round inverse : Str length → Rounds p)
  program : Str length → Block p → Block p
  inverse_round : ∀ ρ ℓ x, inverse (pub ρ) ℓ (round (pub ρ) ℓ x) = x

namespace Generator
variable {p : Params} (G : Generator p)

abbrev Coins : Type := Str G.r₀ × Key p × Str G.r₁

/-- **Definition 4.4.** A compiler outputs the key `k` that it finds among its coins. The coins `ρ₀` determine the round
permutations and are included in `W`. -/
structure IsCompiler : Prop where
  key : ∀ ρ₀ k ρ₁, G.key (ρ₀, k, ρ₁) = k
  round : ∀ ρ₀ k ρ₁, G.round (G.pub (ρ₀, k, ρ₁)) = G.round (G.pub (ρ₀, 0, 0))
  included : ∀ ρ₀ k ρ₁, List.ofFn ρ₀ <+: List.ofFn (G.pub (ρ₀, k, ρ₁))

/-- The correctness error `η`: the probability that the program and the cipher differ on a uniform input. -/
def error : ℝ :=
  (unif (G.Coins × Block p)).pr fun (ρ, v) => G.program (G.pub ρ) v ≠ encrypt (G.round (G.pub ρ)) (G.key ρ) v

/-- The generator's coins, with the access pattern of a uniform input. -/
def access : Law (G.Coins × Addresses p) :=
  (unif (G.Coins × Block p)).map fun (ρ, v) => (ρ, accessPattern (G.round (G.pub ρ)) (G.key ρ).1 v)

/-- The adversary's input `(W, c, T[c])` for uniform addresses `c`, with the key that it has to find. -/
def leakage : Law ((Str G.length × Addresses p × Entries p) × Key p) :=
  (unif (G.Coins × Addresses p)).map fun (ρ, c) => ((G.pub ρ, c, entries (G.key ρ).1 c), G.key ρ)

end Generator

/-- The parameters and the size `2 ^ a` of a table are computed in unary in polynomial time, so they are polynomially
bounded. The operations take polynomial time too. -/
structure Params.IsEfficient (p : ℕ → Params) : Prop where
  sizes : PolyTime fun t => ((p t).n, (p t).L, 2 ^ (p t).a, (p t).b, (p t).n')
  op : Efficient fun t ((ℓ, x, y) : Fin (p t).L × Str (p t).b × Str (p t).b) =>
    (((p t).op ℓ).combine x y, ((p t).op ℓ).undo x y, ((p t).op ℓ).solve x y)

namespace Generator
variable {p : ℕ → Params} (s : Setting) (G : ∀ t, Generator (p t))

/-- The generator runs in polynomial time, and so do the maps that `W` describes. This covers the paper's case, in which
`W` contains circuits for these maps. -/
structure IsEfficient : Prop where
  params : Params.IsEfficient p
  sizes : PolyTime fun t => ((G t).r₀, (G t).r₁, (G t).length)
  key : s.Deterministic fun t => (G t).key
  pub : s.Deterministic fun t => (G t).pub
  round : s.Deterministic fun t ((W, ℓ, x) : _ × _ × _) => (G t).round W ℓ x
  inverse : s.Deterministic fun t ((W, ℓ, x) : _ × _ × _) => (G t).inverse W ℓ x
  program : s.Deterministic fun t ((W, v) : _ × _) => (G t).program W v

def IsCorrect : Prop := Negligible fun t => (G t).error

/-- Given `W` and the leakage, every efficient adversary fails to output the whole key with probability at least `δ`. -/
def UnbreakableUnderLeakage (δ : ℕ → ℝ) : Prop := s.Unpredictable (fun t => (G t).leakage) fun t => 1 - δ t

/-- **Definition 4.3.** The program is almost always right. The addresses look uniform, even given the generator's coins. And
for some fixed `d`, every efficient adversary misses the key at least once in `t ^ d` times, in spite of the leakage. -/
structure IsSecure : Prop where
  correct : IsCorrect G
  pseudorandom : s.Indistinguishable (fun t => (G t).access) fun _ => unif _
  unbreakable : ∃ d : ℕ, UnbreakableUnderLeakage s G fun t => 1 / t ^ d

/-- The access pattern is statistically uniform, even given the generator's coins. -/
def HasUniformAccess : Prop := Negligible fun t => statDist (G t).access (unif _)

end Generator

/-- There is a secure white-box generator. -/
def Setting.HasGenerator (s : Setting) : Prop :=
  ∃ (p : ℕ → Params) (G : ∀ t, Generator (p t)), Generator.IsEfficient s G ∧ Generator.IsSecure s G

/-- There is a secure compiler. -/
def Setting.HasCompiler (s : Setting) : Prop :=
  ∃ (p : ℕ → Params) (G : ∀ t, Generator (p t)), Generator.IsEfficient s G ∧ Generator.IsSecure s G ∧ ∀ t, (G t).IsCompiler

end WhiteBox
