import LpnToLwe.Basic.Indistinguishable
import LpnToLwe.Circuits.Space

/-!
# Generators that run in small space

All that the proofs take from the one-way function is a pseudorandom generator whose output bits can be computed one
at a time in little space. The programs of Definition 14.3 are random. Here they are fixed programs that read a long
public random string.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography

/-- **Definition 14.3.** A generator with a seed of `space` bits, and one output symbol of `b` bits for each element of
`κ`. The public string and the seed may have any joint distribution. -/
structure Generator (κ : Type) (b space time : ℕ) where
  Pub : Type
  [fintype : Fintype Pub]
  law : Law ((Pub → F2) × Str space)
  out : (Pub → F2) × Str space → κ → Str b
  computes : ∀ i t, Computes (Set.range (fun p z => z.1 p) ∪ Set.range fun r z => z.2 r) space time
    {fun z : (Pub → F2) × Str space => out z i t}

attribute [instance] Generator.fintype

/-- The output is pseudorandom given the public string. The attacker sees an affine function of the public bits, plus
one entry of a table for each output symbol. -/
def Generator.Secure {κ : Type} [Fintype κ] {b space time : ℕ} (G : Generator κ b space time) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ (X : Type) [AddCommGroup X], ∀ g ∈ affineIn (Set.range fun p (pub : G.Pub → F2) => pub p) X,
    ∀ table : κ → Str b → X,
      (G.law.map fun z => g z.1 + ∑ i, table i (G.out z i)) ≋[S, ε]
        G.law.bind fun z => _root_.law fun u : κ → Str b => g z.1 + ∑ i, table i (u i)

/-- There are secure generators with up to `N` output symbols of `b` bits. -/
def HasGenerator (S : ℕ) (ε : ℝ) (N b space time : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ N → ∃ G : Generator κ b space time, G.Secure S ε

end LpnToLwe
