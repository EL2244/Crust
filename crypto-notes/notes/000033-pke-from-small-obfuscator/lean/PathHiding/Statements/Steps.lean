import PathHiding.Definitions.Scheme

/-!
# The two halves of the proof, with their losses

These are the theorems of Part II. Each is about one value of the parameters. Apart from Proposition 8.6, each loses only
a fixed power of the sizes involved. The main theorem can be trusted without reading this file.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-! ## A compressing obfuscator hides one path -/

/-- **Theorem 11.1.** One algorithm, in time polynomial in its input and in `2 ^ l`, turns a tree program, a generator and
an obfuscator into an encoding of the program. It needs an obfuscator that takes large enough circuits, and that saves a
factor of about the depth. The encoding is correct if the obfuscator is, and it is path hiding with a polynomial loss.
The lengths of its coins and its output depend on the obfuscator only through the length of an obfuscated program. -/
def PathHidingFromObfuscator : Prop :=
  ∃ (e : ℕ) (E : ∀ I : Ingredients, EncodingCircuits I.P.stateLength I.d I.m), PolyTime E ∧
    (∀ (I : Ingredients) (O : CircuitObfuscator I.l I.s), O.length = I.O.length →
      (E { I with O }).coins = (E I).coins ∧ (E { I with O }).length = (E I).length) ∧
    ∀ I : Ingredients, (I.P.size + I.l + I.N + I.G.1 + 2) ^ e ≤ I.s → 4 * (I.d + 1) * I.O.work ≤ 2 ^ I.l →
      let B := (2 ^ I.l + I.O.evalCircuit.1) ^ e
      (E I).size ≤ B ∧ (I.O.Correct → (E I).encoding.Correct I.P.program) ∧
        ∀ S ε, Pseudorandom (law I.G.run) (S + B) ε → I.O.Hides (S + B) ε →
          (E I).encoding.HidesPath I.P.program S (B * ε)

/-- **Lemma 8.4(b).** A correct encoding of the punctured form of `P` gives a correct encoding of `P`. If it is path hiding,
then the encoding of a root can be simulated from any one leaf, the sibling states and the output there. -/
def SimulationFromSiblings : Prop :=
  ∀ (State Out : Type) [Zero State] [Zero Out] (P : TreeProgram State Out) (d : ℕ)
    (E : Encoding (Punctured State Out d) Out d),
    (E.Correct (P.punctured d) → ∀ a ρ z, E.read (E.enc (whole a) ρ) z = P.value a z) ∧
      ∀ S ε, E.HidesPath (P.punctured d) S ε →
        ∀ a z, law (E.enc (whole a)) ≈[S, ε] law (E.enc (dummy z (P.coPath a z) (P.value a z)))

/-- **Proposition 8.6.** Path hiding gives obfuscation for all circuits with `t` inputs, at a loss of `2 ^ t`. The
obfuscation of `c` is an encoding of `root c`, a state of a tree program that depends only on `t` and `s`. That state takes
no gates to compute, so it consists of constants and bits of `c`. -/
def ObfuscationFromPathHiding : Prop :=
  ∃ (P : ∀ t s, ProgramCircuits t s) (root : ∀ t s, Description t s → Str (P t s).stateLength),
    PolyTime (fun p : ℕ × ℕ => P p.1 p.2) ∧ Efficient (fun p : ℕ × ℕ => root p.1 p.2) ∧
      (∀ t s, HasCirc (root t s) 0) ∧ (∀ t s c, (P t s).program.value (root t s c) = c.run) ∧
      ∀ t s (E : Encoding (Str (P t s).stateLength) (Str s) t) S ε, E.HidesPath (P t s).program S ε →
        ∀ c c' : Description t s, c.run = c'.run → law (E.enc (root t s c)) ≈[S, 2 ^ t * ε] law (E.enc (root t s c'))

/-! ## Hiding one path is enough for encryption -/

/-- **Theorem 9.3(a).** With all but a fraction `2 ^ (-N)` of the keys, the receiver always obtains the sender's session
key. -/
def EncapsulationIsCorrect : Prop :=
  ∀ N (K : Scheme N), K.PartsAreCorrect →
    (K.keyGen.pr fun k => ∃ x, K.decapsulate k.2 (K.encapsulate k.1 x).1 ≠ (K.encapsulate k.1 x).2) ≤ 1 / 2 ^ N

/-- **Theorem 9.3(b).** The ciphertext and the session key together look uniform, even to an attacker who can decapsulate
every other ciphertext. -/
def EncapsulationIsSecure : Prop :=
  ∃ e, ∀ N B (K : Scheme N), K.PartsHaveSize B → K.PartsAreCorrect →
    let C := (N + B + 2) ^ e
    ∀ S ε, K.PartsAreSecure (S + C) ε →
      (K.view fun pk => law (K.encapsulate pk)) ≈[S, C * (ε + 1 / 2 ^ N)] K.view fun _ => unif _

/-- **Proposition 9.4.** The encryption of a bit is correct, and secure against chosen ciphertexts. -/
def EncryptionIsSecure : Prop :=
  ∃ e, ∀ N B (K : Scheme N), K.PartsHaveSize B → K.PartsAreCorrect →
    let C := (N + B + 2) ^ e
    K.encryption.CorrectForMostKeys (1 / 2 ^ N) ∧
      ∀ S ε, K.PartsAreSecure ((S + 1) * C) ε → K.encryption.CCA S (C * (ε + (S + 1) / 2 ^ N))

/-! ## The two halves fit together -/

/-- **Section 12.1.** A generator and a compressing obfuscator for large enough circuits supply all the parts of the scheme,
with a polynomial loss. The three algorithms of the scheme run in time polynomial in the two primitives and in `2 ^ l`. -/
def SchemeFromObfuscator : Prop :=
  ∃ (e : ℕ) (K : ∀ I : Primitives, Scheme I.N),
    Samplable (fun I => (K I).encryption.gen) ∧ PPT (fun I => Function.uncurry (K I).encryption.enc) ∧
      Efficient (fun I => Function.uncurry (K I).encryption.dec) ∧
      ∀ I : Primitives, (I.l + I.N + I.G.1 + 2) ^ e ≤ I.s → I.s * I.O.work ≤ 2 ^ I.l →
        let B := (2 ^ I.l + I.O.evalCircuit.1) ^ e
        (K I).PartsHaveSize B ∧ (I.O.Correct → (K I).PartsAreCorrect) ∧
          ∀ S ε, Pseudorandom (law I.G.run) (S + B) ε → I.O.Hides (S + B) ε → (K I).PartsAreSecure S (B * ε)

end PathHiding
