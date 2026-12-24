import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.Compression.Noise.NoisePolynomial
import Foundations.Math.Span
import Foundations.PolyTime.Bits.Renaming
import Foundations.PolyTime.Bits.Spanned
import Foundations.PolyTime.Circuit.Sized

/-! # Computable noise specifications

By the last part of Proposition 13.16, the circuits of the noise are written from lists of windows and from the noise
products with their frames and helper frames. `UChart` says that the latter are computable in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Unif BiasedNoise

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X : α → Type} {G : Type} [Coded G]

/-- From the input `e a`, the noise products of `A a` are listed in polynomial time, and the frames and helper frames of
their factors are computed. -/
structure UChart (e : α → Unif.Tree) (A : ∀ a, Chart (X a) G) [∀ a, Coded (A a).Plane] : Prop where
  planes : Listed e fun a => (A a).Plane
  frame : PTime e fun a => (A a).frame
  helper : PTime e fun a => (A a).helper

theorem UChart.pull {A : ∀ a, Chart (X a) G} [∀ a, Coded (A a).Plane] (h : UChart e A) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : UChart e' fun a => A (φ a) :=
  ⟨h.planes.pull φ hφ, h.frame.pull φ hφ, h.helper.pull φ hφ⟩

end Pke.IndependentFactors
