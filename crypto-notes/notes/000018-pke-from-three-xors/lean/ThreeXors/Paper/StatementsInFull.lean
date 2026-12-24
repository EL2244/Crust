import ThreeXors.Paper.Definitions

/-! # The theorems in full

These are the three theorems of Section 11. They add three kinds of obfuscator to the main theorem, and allow two other
assumptions. The attackers are a parameter, so that the same text serves for the quantum theorem. The security
parameter λ is written t. -/

noncomputable section
namespace ThreeXors.Paper
open Complexity Cryptography

/-! ## Attackers -/

/-- A kind of attacker, given by its notions of security at the size S and the advantage ε. -/
structure Attackers where
  /-- Given the index k and `f k x`, attackers do not find a preimage. -/
  OneWay {K : Type} [Bits K] {n m : ℕ} (index : Law K) (f : K → Str n → Str m) (S : ℕ) (ε : ℝ) : Prop
  /-- Attackers do not tell μ from ν. -/
  Indist {X : Type} [Bits X] (μ ν : Law X) (S : ℕ) (ε : ℝ) : Prop
  /-- E resists their adaptive chosen-ciphertext attacks. -/
  CCA {p s c : ℕ} (E : Encryption (Str p) (Str s) F2 (Str c)) (S : ℕ) (ε : ℝ) : Prop
  /-- On every input x, one attacker of size S outputs a bit with the law `A x`. -/
  Computes {X : Type} [Bits X] (A : X → Law F2) (S : ℕ) : Prop

/-- Classical circuits. A probabilistic circuit is a uniformly chosen member of a finite family (Definition 12.1). -/
def circuits : Attackers where
  OneWay := OneWayFamily
  Indist μ ν S ε := μ ≈[S, ε] ν
  CCA E := E.CCA
  Computes A S := ∃ (r : ℕ) (C : Fin (r + 1) → _ → F2), (∀ i, HasCirc (C i) S) ∧ ∀ x, A x = law (C · x)

/-! ## Descriptions of circuits, and their obfuscators -/

/-- **Definition 12.10.** The description of a circuit with l inputs, s inner wires and m outputs has a truth table for
each pair of wires. If l > 0, then every circuit with s gates has one, which can be found in polynomial time
(`gate_lists_have_descriptions` in `Sanity`). -/
abbrev Description (l s m : ℕ) : Type := Fin (l + s + m) → Fin (l + s + m) → F2 → F2 → F2

/-- The first l wires are the inputs. Any other wire i starts at 0 and, for each j < i in turn, applies the table
`c i j` to its current value and wire j. -/
def Description.wire {l s m : ℕ} (c : Description l s m) (x : Str l) (i : Fin (l + s + m)) : F2 :=
  if h : i.val < l then x ⟨i, h⟩
  else Fin.foldl i (fun v j => c i (j.castLE i.2.le) v (c.wire x (j.castLE i.2.le))) 0
termination_by i.val

/-- The last m wires are the outputs. -/
def Description.run {l s m : ℕ} (c : Description l s m) (x : Str l) : Str m := fun o => c.wire x (o.natAdd (l + s))

/-- **Definition 12.49.** An obfuscator for descriptions with l inputs, t inner wires and t outputs. It uses r coins and
writes programs of p bits. -/
structure DescriptionObfuscator (l t r p : ℕ) where
  obf : Description l t t × Str r → Str p
  eval : Str p × Str l → Str t

namespace DescriptionObfuscator
variable {l t r p : ℕ} (O : DescriptionObfuscator l t r p)

/-- With the coins ρ, the obfuscator is correct on all descriptions and inputs. -/
def CorrectWith (ρ : Str r) : Prop := ∀ c x, O.eval (O.obf (c, ρ), x) = c.run x

/-- The obfuscations of two circuits with the same function are indistinguishable. -/
def Secure (V : Attackers) (S : ℕ) (ε : ℝ) : Prop := ∀ c c' : Description l t t, c.run = c'.run →
  V.Indist (law fun ρ => O.obf (c, ρ)) (law fun ρ => O.obf (c', ρ)) S ε

/-- Both maps have circuits with at most T gates, input bits and output bits. -/
def HasSize (T : ℕ) : Prop := HasCirc O.obf T ∧ HasCirc O.eval T ∧ len (Description l t t) + r ≤ T ∧ p + l ≤ T

end DescriptionObfuscator

/-! ## The conclusions -/

section
variable (V : Attackers)

/-- The library's `CCAEncryptionExists`, against V. -/
def Attackers.CCAEncryptionExists (L : Level) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ t, Encryption (Str (p t)) (Str (s t)) F2 (Str (c t))),
    Encryption.IsEfficient E ∧ L fun t S ε => (E t).CorrectForMostKeys ε ∧ V.CCA (E t) S ε

/-- There are perfectly correct obfuscators for A log t inputs that are t^j-secure for every j. Their size t^a does not
depend on A, so it is below that of the truth table by any desired power of t. -/
def Attackers.ShortInputObfuscatorsExist : Prop :=
  ∃ a, ∀ A, ∃ (r p : ℕ → ℕ) (O : ∀ t, DescriptionObfuscator (A * Nat.log 2 t) t (r t) (p t)),
    (∀ t ρ, (O t).CorrectWith ρ) ∧ Polynomially fun t S ε => (O t).HasSize (t ^ a) ∧ (O t).Secure V S ε

/-- There are perfectly correct and 2^t-secure obfuscators that are computed by circuits of polynomial size. -/
def Attackers.PerfectObfuscatorsExist : Prop :=
  ∃ (a : ℕ) (r p : ℕ → ℕ) (O : ∀ t, DescriptionObfuscator t t (r t) (p t)),
    (∀ t ρ, (O t).CorrectWith ρ) ∧ Exponentially fun t S ε => (O t).HasSize (t ^ a) ∧ (O t).Secure V S ε

/-- There is a polynomial-time obfuscator with a common random string w of q(t) bits. All strings but a fraction 2^-t
make it perfectly correct and 2^t-secure, even if the circuits and the distinguisher depend on the string. -/
def Attackers.ObfuscatorWithSetupExists : Prop :=
  ∃ (q r p : ℕ → ℕ) (O : ∀ t, Str (q t) → DescriptionObfuscator t t (r t) (p t)), PolyTime q ∧ PolyTime r ∧
    Efficient (fun t ((w, y) : Str (q t) × _) => (O t w).obf y) ∧
    Efficient (fun t ((w, y) : Str (q t) × _) => (O t w).eval y) ∧
    Exponentially fun t S ε =>
      ((unif (Str (q t))).pr fun w => ¬((∀ ρ, (O t w).CorrectWith ρ) ∧ (O t w).Secure V S ε)) ≤ ε

/-- There is a polynomial-time obfuscator without setup that is 2^t-secure and errs on at most a fraction 2^-t of its
coins. -/
def Attackers.PlainObfuscatorExists : Prop :=
  ∃ (r p : ℕ → ℕ) (O : ∀ t, DescriptionObfuscator t t (r t) (p t)),
    PolyTime r ∧ Efficient (fun t => (O t).obf) ∧ Efficient (fun t => (O t).eval) ∧
    Exponentially fun t S ε => ((unif (Str (r t))).pr fun ρ => ¬(O t).CorrectWith ρ) ≤ ε ∧ (O t).Secure V S ε

/-- Parts (a) and (b) of Theorem 11.1. -/
def Attackers.PolynomialConclusions : Prop := V.CCAEncryptionExists Polynomially ∧ V.ShortInputObfuscatorsExist

/-- Parts (a) to (d) of Theorem 11.2. -/
def Attackers.SubexponentialConclusions : Prop := V.CCAEncryptionExists Exponentially ∧
  V.PerfectObfuscatorsExist ∧ V.ObfuscatorWithSetupExists ∧ V.PlainObfuscatorExists

/-- Against polynomial size the assumption gives the conclusions of Theorem 11.1, and against subexponential size those
of Theorem 11.2. -/
def Attackers.Suffices (assumption : Level → Prop) : Prop :=
  (assumption Polynomially → V.PolynomialConclusions) ∧ (assumption Subexponentially → V.SubexponentialConclusions)

/-! ## The assumptions -/

/-- `HardToInvert`, against V and with η in place of 1/2. -/
def Attackers.HardToInvert {k : ℕ} (P : Str k → F2) (m : ℕ → ℕ) (η : ℝ) (L : Level) : Prop :=
  AtPowersOfTwo L fun n _ S => V.OneWay (unif (Tuples n (m n) k)) (localFunction P) S η

/-- For a uniform public index w and a uniform seed x, attackers of size S that see w tell `F w x` from a uniform string
with advantage at most ε. -/
def Attackers.Pseudorandom {K : Type} [Bits K] [Finite K] [Nonempty K] {n m : ℕ} (F : K → Str n → Str m)
    (S : ℕ) (ε : ℝ) : Prop :=
  V.Indist (law fun ((w, x) : K × Str n) => (w, F w x)) (unif (K × Str m)) S ε

/-- Goldreich's function is pseudorandom with advantage ε, given the positions. -/
def Attackers.GoldreichIsPseudorandom {k : ℕ} (P : Str k → F2) (m : ℕ → ℕ) (ε : ℝ) (L : Level) : Prop :=
  AtPowersOfTwo L fun n _ S => V.Pseudorandom (K := Tuples n (m n) k) (localFunction P) S ε

/-- A k-local map from n bits to m bits: each output has k positions and a predicate. -/
abbrev LocalMap (k n m : ℕ) : Type := Fin m → (Fin k → Fin n) × (Str k → F2)

/-- Each output applies its predicate to the bits of x at its positions. -/
def LocalMap.run {k n m : ℕ} (F : LocalMap k n m) (x : Str n) : Str m := fun i => (F i).2 (x ∘ (F i).1)

/-- There are k-local generators that are pseudorandom with advantage ε (Definition 12.30). A circuit of polynomial size
computes the predicates and the positions, in binary, from a public index of any length p. With p = 0 they are fixed.
The generator may depend on the size of the attacker, which only weakens the assumption. -/
def Attackers.LocalGeneratorsExist (k : ℕ) (m : ℕ → ℕ) (ε : ℝ) (L : Level) : Prop :=
  ∃ c, AtPowersOfTwo L fun n _ S =>
    ∃ (p : ℕ) (F : Str p → LocalMap k n (m n)), HasCirc F (n ^ c) ∧ V.Pseudorandom (fun w => (F w).run) S ε

/-- **Definition 12.42,** an instance of the hint problem. The circuit g maps n hidden bits x to n strings of n bits. It
comes with two labels for each hidden bit i. The one that the bit selects is string i of g(x), and the other is taken
from the coins z. -/
def hintInstance {n s : ℕ} (g : Description n s (n * n)) (x : Str n) (z : Fin n → F2 → Str n) :
    Description n s (n * n) × (Fin n → F2 → Str n) :=
  (g, fun i b j => if b = x i then g.run x (finProdFinEquiv (i, j)) else z i b j)

/-- The hint problem is hard in the worst case: every attacker of size S has some g and x for which it finds the first
hidden bit with probability below 1/2 + 1/S. -/
def Attackers.HintProblemIsHard (L : Level) : Prop :=
  AtPowersOfTwo L fun n _ S => ∀ A, V.Computes A S → ∃ (g : Description n (n ^ 3) (n * n)) (x : Str n),
    ((law (hintInstance g x)).bind A).pr (· = x 0) < 1 / 2 + 1 / S

end

/-! ## The theorems -/

/-- The theorems of Section 11 against V. In the first, an inverter may succeed with probability η. -/
structure TheoremsAgainst (V : Attackers) (η : ℝ) : Prop where
  /-- **Theorems 11.1 and 11.2,** for every balanced predicate and, as in Remark 15.16, every polynomial stretch. -/
  fromOneWayness : ∀ k (P : Str k → F2) m, IsBalanced P → HasPolynomialStretch m → V.Suffices (V.HardToInvert P m η)
  /-- **Theorem 11.3(a).** Any local generator with a small constant advantage suffices, if the hint problem is hard.
  Here ε is not named, so in effect pseudorandomness is assumed for every ε > 0. The paper's proof fixes one value,
  which depends only on k and d. -/
  fromLocalGenerators : ∀ k d, 0 < d → ∃ ε > 0,
    V.Suffices fun L => V.LocalGeneratorsExist k (outputs d) ε L ∧ V.HintProblemIsHard L
  /-- **Theorem 11.3(b).** So does the pseudorandomness of Goldreich's function, for any predicate. -/
  fromPseudorandomness : ∀ k d, 0 < d → ∃ ε > 0,
    ∀ P : Str k → F2, V.Suffices (V.GoldreichIsPseudorandom P (outputs d) ε)

/-- **Theorems 11.1 to 11.3.** -/
def TheoremsInFull : Prop := TheoremsAgainst circuits (1 / 2)

end ThreeXors.Paper
