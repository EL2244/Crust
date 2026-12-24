import ThreeXors.Paper.General.Hypothesis

/-! # The general construction

The abstract says that the only role of Goldreich's function is in the proof of security. The formal counterpart has
two halves. First, one family of schemes is fixed before any hard problem. Its machines are told only a few numbers, it
is correct without any assumption, and the hypothesis alone makes it secure. Second, the hardness of the function
implies that hypothesis, for numbers that do not depend on the predicate. The statements are about the maps that the
machines compute, and not about their steps. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Complexity Cryptography

/-! ## What the machines are told -/

/-- The parameters of a scheme are a setting (W, j) and a scale m. -/
@[ext] structure Parameters (κ c₀ : ℕ) extends Setting κ c₀ where
  m : ℕ
  isScale : c₀ ≤ m

/-- An obfuscator is also told the number l of inputs and the size t of its circuits. -/
@[ext] structure ObfuscatorParameters (κ c₀ : ℕ) extends Parameters κ c₀ where
  (l t : ℕ)
  small : l ≤ 2 ^ m ∧ t ≤ 2 ^ m

variable {κ c₀ : ℕ}

/-- A machine receives these numbers in unary, and no advice. -/
instance : Coded (Parameters κ c₀) := .comap (fun p => (p.W, p.j, p.m)) fun _ _ => by simp [Parameters.ext_iff]

instance : Coded (ObfuscatorParameters κ c₀) :=
  .comap (fun p => (p.W, p.j, p.m, p.l, p.t)) fun _ _ => by simp [ObfuscatorParameters.ext_iff]

/-- The construction works at the two scales m and U m. At the larger one, tables have n₁ = U² m coordinates. Keys,
coins, ciphertexts, common random strings and obfuscated programs all have this many bits, 2^(a₀ n₁). -/
def Parameters.length (p : Parameters κ c₀) (a₀ : ℕ) : ℕ := 2 ^ (a₀ * (p.U ^ 2 * p.m))

/-- What the schemes of scale m need for β bits of security: the hypothesis holds at both scales, with a · (β + n₁)
bits. The paper writes H* for this. -/
def Setting.HypothesisFor (s : Setting κ c₀) (a m β : ℕ) : Prop :=
  ∀ z ∈ [m, s.U * m], s.Hypothesis z (2 ^ (a * (β + s.U ^ 2 * m)))

/-! ## One construction for every hard problem -/

/-- **Definition 12.48.** The three maps of an encryption scheme whose keys, coins and ciphertexts have B bits. -/
structure EncryptionMaps (B : ℕ) where
  gen : Str B → Str B
  enc : Str B × F2 × Str B → Str B
  dec : Str B × Str B → Option F2

/-- The scheme with these maps. Its secret key is the string of coins from which the public key is computed. -/
def EncryptionMaps.scheme {B : ℕ} (E : EncryptionMaps B) : Encryption (Str B) (Str B) F2 (Str B) where
  gen := law fun ρ => (E.gen ρ, ρ)
  enc pk b := law fun r => E.enc (pk, b, r)
  dec ρ c := E.dec (ρ, c)

/-- **Theorem 29.11(a).** Three machines compute the schemes E, in time polynomial in the length of their strings.
Almost all keys are correct, and the hypothesis gives β bits of security against chosen ciphertexts, for β ≤ 2^m - 2
(the paper has 2^m). -/
structure EncryptionWorks (κ c₀ a₀ a : ℕ) (E : ∀ p : Parameters κ c₀, EncryptionMaps (p.length a₀)) : Prop where
  efficient : Efficient (fun p => (E p).gen) ∧ Efficient (fun p => (E p).enc) ∧ Efficient (fun p => (E p).dec)
  correct : ∀ p, (E p).scheme.CorrectForMostKeys (1 / 2 ^ 2 ^ p.m)
  secure : ∀ p β, β + 2 ≤ 2 ^ p.m → p.HypothesisFor a p.m β → (E p).scheme.CCA (2 ^ β) (1 / 2 ^ β)

/-- **Theorem 29.11(b).** Two machines compute the obfuscators O, which have a common random string w. Almost every
string makes the obfuscator perfectly correct, and as secure as the hypothesis allows, less one bit for each input. -/
structure ObfuscationWorks (κ c₀ a₀ a : ℕ) (O : ∀ p : ObfuscatorParameters κ c₀,
    Str (p.length a₀) → DescriptionObfuscator p.l p.t (p.length a₀) (p.length a₀)) : Prop where
  efficient : Efficient (fun p => Function.uncurry fun w => (O p w).obf) ∧
    Efficient (fun p => Function.uncurry fun w => (O p w).eval)
  good : ∀ p, 1 - 1 / 2 ^ 2 ^ p.m ≤ (unif _).pr fun w => (∀ ρ, (O p w).CorrectWith ρ) ∧
    ∀ β, p.HypothesisFor a p.m β → (O p w).Secure circuits (2 ^ β) (2 ^ p.l / 2 ^ β)

/-- What Section 29 proves for its absolute constants κ, c₀, a₀ and a. -/
structure ConstructionWorks (κ c₀ a₀ a : ℕ) : Prop where
  encryption : ∃ E, EncryptionWorks κ c₀ a₀ a E
  obfuscation : ∃ O, ObfuscationWorks κ c₀ a₀ a O
  /-- **Proposition 29.12.** In any one setting, the hypothesis gives all the conclusions of Theorems 11.1 and 11.2. -/
  asymptotically : ∀ s : Setting κ c₀, circuits.Suffices s.HypothesisHolds
  /-- From **Lemma 29.4(c).** In every setting the trees fit on their coordinates. -/
  fits : ∀ (s : Setting κ c₀) z, 0 < z → (s.tree z).Fits

/-- **The general construction.** -/
def GeneralConstruction : Prop := ∃ κ > 0, ∃ c₀ a₀ a, ConstructionWorks κ c₀ a₀ a

/-! ## The function enters only through the hypothesis

These statements hold whatever κ, c₀ and a are, so they apply to the constants of the construction. -/

/-- **Section 29.6.** In some setting, a local generator with the advantage 1/W and a hard hint problem give the
hypothesis. `GeneratorsGivePads` in `PadStatements` says which settings serve. -/
def LocalGeneratorsGiveHypothesis : Prop := ∀ κ > 0, ∀ c₀ k, ∀ d > 0, ∃ s : Setting κ c₀,
  ∀ L ∈ ({Polynomially, Subexponentially} : Set Level),
    circuits.LocalGeneratorsExist k (outputs d) (1 / s.W) L → circuits.HintProblemIsHard L → s.HypothesisHolds L

/-- So does the one-wayness of Goldreich's function, with M(n) outputs. The setting is chosen before the predicate. -/
def OneWaynessGivesHypothesis : Prop := ∀ κ > 0, ∀ c₀ k M, HasPolynomialStretch M → ∃ s : Setting κ c₀,
  ∀ P : Str k → F2, IsBalanced P →
    ∀ L ∈ ({Polynomially, Subexponentially} : Set Level), HardToInvert P M L → s.HypothesisHolds L

/-- **The two halves meet.** In such a setting the schemes have strings of 2^O(m) bits, and they have what they need
to resist every polynomial size, or some subexponential size. -/
def HalvesMeet : Prop := ∀ κ c₀ a (s : Setting κ c₀),
  (s.HypothesisHolds Polynomially → ∀ q, ∀ᶠ m in atTop, s.HypothesisFor a m (q * m)) ∧
  (s.HypothesisHolds Subexponentially → ∃ r > 1, ∀ᶠ m in atTop, s.HypothesisFor a m (2 ^ (m / r)))

/-- The encryption scheme with the parameters p has β bits of security. So have the obfuscators, less one bit for each
input, for almost every common random string. -/
def SecureAt {a₀ : ℕ} (E : ∀ p : Parameters κ c₀, EncryptionMaps (p.length a₀)) (O : ∀ p : ObfuscatorParameters κ c₀,
    Str (p.length a₀) → DescriptionObfuscator p.l p.t (p.length a₀) (p.length a₀)) (p : Parameters κ c₀) (β : ℕ) : Prop :=
  (E p).scheme.CCA (2 ^ β) (1 / 2 ^ β) ∧ ∀ l t small, 1 - 1 / 2 ^ 2 ^ p.m ≤ (unif _).pr fun w =>
    (∀ ρ, (O ⟨p, l, t, small⟩ w).CorrectWith ρ) ∧ (O ⟨p, l, t, small⟩ w).Secure circuits (2 ^ β) (2 ^ l / 2 ^ β)

/-- **The function's only role is in the proof of security** (Remark 29.15). One family of encryption schemes and
obfuscators is fixed first. The locality k and the number M of outputs then determine a setting. If Goldreich's function
is one-way for some balanced predicate, then in this setting these very schemes resist every polynomial size, or some
subexponential size. -/
def SameSchemesForEveryFunction : Prop := ∃ κ c₀ a₀ a E O,
  EncryptionWorks κ c₀ a₀ a E ∧ ObfuscationWorks κ c₀ a₀ a O ∧
  ∀ k M, HasPolynomialStretch M → ∃ s, ∀ P : Str k → F2, IsBalanced P →
    (HardToInvert P M Polynomially → ∀ q, ∀ᶠ m in atTop, ∃ h, SecureAt E O ⟨s, m, h⟩ (q * m)) ∧
    (HardToInvert P M Subexponentially → ∃ r > 1, ∀ᶠ m in atTop, ∃ h, SecureAt E O ⟨s, m, h⟩ (2 ^ (m / r)))

end ThreeXors.Paper
