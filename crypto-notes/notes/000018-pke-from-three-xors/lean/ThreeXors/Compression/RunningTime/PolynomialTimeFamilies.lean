import ThreeXors.Compression.Decoding.RandomTablesOfPrograms
import ThreeXors.Compression.Decoding.SeededCompressionSchemes
import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorsAndGenerators
import ThreeXors.PublicKeys.Encryption.SchemesAndEncapsulations
import Foundations.PolyTime.Circuit.Sized
import Foundations.PolyTime.Program.Vector

/-! # Computable families of schemes

Each step from a noise system to encryption comes with a claim about running time, as in Theorems 13.8(c), 14.2(d) and
14.3(d). This file says what it means for a family of generators, encodings, compression schemes, obfuscators or
encryption schemes to be computed in polynomial time from the inputs `e a`. Where the size of a circuit matters for
compression, the circuit must be written. Other maps only have to be computed. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type}

/-- A family of spaces of bit strings, whose elements and positions are represented as data. -/
structure Spaces (α : Type) : Type 1 where
  /-- The underlying spaces. -/
  carrier : α → Type
  [bits : ∀ a, Bits (carrier a)] [coded : ∀ a, Coded (carrier a)] [codedIdx : ∀ a, Coded (Idx (carrier a))]
  [group : ∀ a, AddCommGroup (carrier a)] [linear : ∀ a, LinearBits (carrier a)] [finite : ∀ a, Finite (carrier a)]

attribute [instance] Spaces.bits Spaces.coded Spaces.codedIdx Spaces.group Spaces.linear Spaces.finite

/-- A family of generators with one bit of stretch, for whose output bits branching programs of size `c` are written in
polynomial time. -/
structure UStep (e : α → Unif.Tree) {n : α → ℕ} (G : ∀ a, V (n a) → V (n a) × F2) (c : α → ℕ) : Prop where
  seed : PTime e n
  size : PTime e c
  progs : UProgs e G c

section Texts
variable {n₁ n₂ d : α → ℕ} {Ω K K' A R T : α → Type} [∀ a, Bits (Ω a)] [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))]
  [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))] [∀ a, Bits (K' a)] [∀ a, Coded (K' a)]
  [∀ a, Coded (Idx (K' a))] [∀ a, Bits (A a)] [∀ a, Coded (A a)] [∀ a, Coded (Idx (A a))] [∀ a, Bits (R a)]
  [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, Bits (T a)] [∀ a, Coded (T a)] [∀ a, Coded (Idx (T a))]

/-- The encodings `X a` are computable: their tables have polynomial length, the work on the seeds takes polynomial
time, and a circuit of size `σ` for each entry is written in polynomial time. -/
structure UTables (e : α → Unif.Tree) (X : ∀ a, SeededTables (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (d a))
    (σ : α → ℕ) : Prop where
  rows : PTime e n₁
  cols : PTime e n₂
  dim : PTime e d
  points : PBound e fun a => 2 ^ (n₁ a + n₂ a)
  spaces : PSpace e Ω ∧ PSpace e K ∧ PSpace e K' ∧ PSpace e A ∧ PSpace e R
  coin : PTime (ext e fun a => K' a × Ω a) fun p => (X p.1).coin p.2.1 p.2.2
  columns : PTime (ext e K') fun p => (X p.1).columns p.2
  ind : PTime (ext e K) fun p => (X p.1).ind p.2
  span : PTime (ext e K) fun p => (X p.1).span p.2
  aux : PTime (ext e fun a => K a × K' a) fun p => (X p.1).aux p.2
  table : UCirc (ext e fun a => V (n₁ a) × V (n₂ a))
    (fun p (q : (A p.1 × Cellwise (V (n₁ p.1)) (V (n₂ p.1)) (Ω p.1)) × R p.1) => (X p.1).table q.1 q.2 p.2)
    fun p => σ p.1

/-- The compression schemes `X a` are computable: their tables have polynomial length, the work on the seeds and the
decoding take polynomial time, and a circuit of size `Z` for `make` is written in polynomial time. -/
structure UTexts (e : α → Unif.Tree) (X : ∀ a, SeededTexts (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (T a))
    (Z : α → ℕ) : Prop where
  rows : PTime e n₁
  cols : PTime e n₂
  points : PBound e fun a => 2 ^ (n₁ a + n₂ a)
  spaces : PSpace e Ω ∧ PSpace e K ∧ PSpace e K' ∧ PSpace e A ∧ PSpace e R ∧ PSpace e T
  coin : PTime (ext e fun a => K' a × Ω a) fun p => (X p.1).coin p.2.1 p.2.2
  columns : PTime (ext e K') fun p => (X p.1).columns p.2
  aux : PTime (ext e fun a => K a × K' a) fun p => (X p.1).aux p.2
  good : PTime (ext e fun a => K a × V (n₁ a) × V (n₂ a)) fun p => (X p.1).good p.2
  read : PTime (ext e fun a => (K a × T a) × V (n₁ a) × V (n₂ a)) fun p => (X p.1).read p.2
  make : UCirc e (fun a (q : (A a × Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) × R a) => (X a).make q.1 q.2) Z
  lens : ∀ a, len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) + len (R a) + len (T a) ≤ Z a

end Texts

/-- The obfuscators `O a` are computable. A circuit for obfuscating, with at most `M` inputs, gates and outputs
together, is written in polynomial time, and evaluation takes polynomial time. -/
structure UObf (e : α → Unif.Tree) {l s r b : α → ℕ} (O : ∀ a, Obf (l a) (s a) (r a) (b a)) (M : α → ℕ) : Prop where
  inputs : PTime e l
  gates : PTime e s
  coins : PTime e r
  /-- The length of an obfuscated program. -/
  text : PTime e b
  /-- The circuit for obfuscating, with `g` gates. Its inputs are the description of a circuit and `r` coins. -/
  maker : ∃ g, UCirc e (fun a => (O a).obf) g ∧ ∀ a, 4 * (l a + s a + s a) ^ 2 + r a + g a + b a ≤ M a
  eval : PTime (ext e fun a => V (b a) × V (l a)) fun p => (O p.1).eval p.2

/-- The encryption schemes `E a` for one bit are computable: their lengths and their three maps take polynomial time. -/
structure UCca (e : α → Unif.Tree) {ω k r c : α → ℕ} (E : ∀ a, Cca.System (V (ω a)) (V (k a)) (V (r a)) F2 (V (c a))) :
    Prop where
  /-- The length of the secret key. -/
  secret : PTime e ω
  /-- The length of the public key. -/
  key_len : PTime e k
  coins : PTime e r
  /-- The length of a ciphertext. -/
  text : PTime e c
  /-- The public key, from the secret key. -/
  key : PTime (ext e fun a => V (ω a)) fun p => (E p.1).key p.2
  enc : PTime (ext e fun a => V (k a) × F2 × V (r a)) fun p => (E p.1).enc p.2.1 p.2.2.1 p.2.2.2
  dec : PTime (ext e fun a => V (ω a) × V (c a)) fun p => (E p.1).dec p.2.1 p.2.2

/-- There is a computable family of encryption schemes for one bit, each of which has the property `Q`. -/
def ExistsUCca (e : α → Unif.Tree)
    (Q : α → ∀ {ω k r c : ℕ}, Cca.System (V ω) (V k) (V r) F2 (V c) → Prop) : Prop :=
  ∃ (ω k r c : α → ℕ) (E : ∀ a, Cca.System (V (ω a)) (V (k a)) (V (r a)) F2 (V (c a))), UCca e E ∧ ∀ a, Q a (E a)

end Pke.IndependentFactors
