import ThreeXors.PublicKeys.KeyEncapsulation.GeneratorsByStretching

/-! # The encodings of the chain

As in Section 14.4, what we encode are the punctured forms of Start and Step. A punctured program can start from a
co-path and an output in place of a root, so its encoding is its own simulator. Together with the generators, these
encodings are the ingredients of the key encapsulation (`parts`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.Keys

open Pke.Path Unif Filter

/-- `T` bounds the lengths and the circuit sizes of an encoding. -/
structure _root_.Pke.Path.Encoding.Sized {St Out : Type} [Bits St] [Bits Out] {r b d : ℕ}
    (B : Encoding St Out (V r) (V b) d) (T : ℕ) : Prop where
  lens : r + b ≤ T
  enc : HasCirc (fun p : St × V r => B.enc p.1 p.2) T
  read : HasCirc (fun p : V b × V d => B.read p.1 p.2) T

variable {n : ℕ}

/-- Encodings of the punctured form of Start, with `r` coins and `b` output bits. -/
abbrev HeadBox (n r b : ℕ) : Type :=
  Encoding (Cut (HeadState n (3 * n) (n + 1) (Session n)) (Tag (3 * n) (n + 1) (Session n)) ((3 * n + 1) * (n + 1)))
    (Tag (3 * n) (n + 1) (Session n)) (V r) (V b) ((3 * n + 1) * (n + 1))

/-- Encodings of the punctured form of Step, with `r` coins and `b` output bits. -/
abbrev LinkBox (n r b : ℕ) : Type :=
  Encoding (Cut (LinkState n) (F2 → Tag (3 * n) (n + 1) (Session n)) (3 * n * (n + 1)))
    (F2 → Tag (3 * n) (n + 1) (Session n)) (V r) (V b) (3 * n * (n + 1))

/-- The ingredients of the chain, from the generators and encodings of the two punctured programs. -/
abbrev parts {r₀ b₀ r₁ b₁ : ℕ} (H : Gens n) (B₀ : HeadBox n r₀ b₀) (B₁ : LinkBox n r₁ b₁) :
    Parts n (3 * n) (n + 1) (Session n) (V r₀) (V b₀) (V r₁) (V b₁) :=
  ⟨H, B₀.simulated, B₁.simulated⟩

end Pke.Keys
