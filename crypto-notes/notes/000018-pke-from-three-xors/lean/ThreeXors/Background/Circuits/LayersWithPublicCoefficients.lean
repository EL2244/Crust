import ThreeXors.ThinTables.Windows.Literals
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Hiding
import Foundations.Prob.Plant

/-! # Layered circuits

Definition 12.8. This is the fixed format in which a circuit of small multiplicative depth is run on tables: it makes
sense over every commutative F₂-algebra, and its public bits act as coefficients. The file also defines weak
pseudorandom functions with uniform evaluation points (`WeakPRF`), which the main theorem does not need. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

open Finset Pke.Keys

/-- For a single uniform key, the values of `f` at `q` uniform points look uniform together with the points. -/
def WeakPRF {κ π : ℕ} (f : V κ → V π → F2) (q s : ℕ) (ε : ℝ) : Prop :=
  Pseudorandom s ε fun p : V κ × (Fin q → V π) => (p.2, fun i => f p.1 (p.2 i))

/-- A layered circuit (Definition 12.8) with public bits Q, inputs I, and the wires W on every level. A wire of level 0
carries an input. A wire of level e + 1 is a sum of products of two wires of level e, where `none` stands for the
constant 1, and each product has a coefficient that is a public bit or a constant. -/
structure Layered (Q I W : Type) : Type where
  /-- The input carried by a wire of level 0. -/
  inp : W → I
  /-- The coefficient with which a product enters a wire of level `e + 1`. -/
  coef : ℕ → W → Option W → Option W → Q ⊕ F2

/-- The value of each wire on each level, when the public bits ρ and the inputs c are elements of an F₂-algebra, such as
bits or tables. -/
def Layered.val {Q I W R : Type} [Fintype W] [CommRing R] [Algebra F2 R] (Γ : Layered Q I W) (ρ : Q → R) (c : I → R) :
    ℕ → W → R
  | 0, w => c (Γ.inp w)
  | e + 1, w => ∑ a : Option W, ∑ b : Option W,
      (Γ.coef e w a b).elim ρ (algebraMap F2 R) * (a.elim 1 (Γ.val ρ c e) * b.elim 1 (Γ.val ρ c e))

end Pke.BiasedNoise
