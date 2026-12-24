import ThreeXors.Background.Circuits.ValuesOfLayeredCircuits
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem
import Foundations.Bits.Field
import Foundations.Bridge.Oracle
import Foundations.Bridge.PolySize
import Foundations.Circuit.Local
import Foundations.Circuit.Select
import Foundations.Math.Fold
import Foundations.Math.Log2
import Foundations.Math.Loss
import Foundations.Math.MvPolyFun
import Foundations.Math.Rank
import Foundations.Notions.EveryLength
import Foundations.PolyTime.Bits.LinearHash
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Bridge.FormulaProgram
import Foundations.PolyTime.Calculus.Budget
import Foundations.PolyTime.Circuit.RichAdvice
import Foundations.PolyTime.Machine.Circuit
import Foundations.Prob.Beside
import Foundations.Prob.Guess
import Foundations.Prob.HashGiven
import Foundations.Prob.Queries
import Foundations.Prob.SharedCirc
import Foundations.Prob.Stream
import Foundations.Prob.Tree
import Foundations.Prob.XorLemma

/-! # Circuit pairs

Invariance under shifts needs the labels and the weak pseudorandom function as layered circuits. `Circuits` is such a
pair, a form of Definition 16.12 with arbitrary dimensions. `Fits` bounds the dimensions. The schemes may depend on them
but not on the gates, so `UCircuits` asks only that everything except the gates can be computed in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Pass

open Filter Notions Pke.Keys Pke.BiasedNoise Unif

/-- A circuit pair. The label circuit `labels` maps `r` public and `v` hidden bits to `v` labels, each made of `R` keys
of `κ` bits, which are on the wires `out` at level `e₀`. The hidden bit to be found is `v₀`. The pad circuit `pad` maps
an evaluation point of `π` bits and a key to the bit on the wire `top` at level `d`. -/
structure Circuits (R : ℕ) : Type where
  /-- The lengths of keys and evaluation points, the numbers of public and hidden bits, the numbers of wires of the two
  circuits, and their depths. -/
  (κ π r v w₀ w₁ e₀ d : ℕ)
  /-- The label circuit. -/
  labels : Layered (Fin r) (Fin v) (Fin w₀)
  /-- The wire that carries each bit of each label. -/
  out : Fin v → Fin R × Fin κ → Fin w₀
  /-- The hidden bit to be found. -/
  v₀ : Fin v
  /-- The pad circuit, which computes the weak pseudorandom function. -/
  pad : Layered (Fin π) (Fin κ) (Fin w₁)
  /-- The output wire of the pad circuit. -/
  top : Fin w₁

namespace Circuits
variable {R : ℕ} (Γ : Circuits R)

/-- The numbers of public bits, inputs and wires of the two circuits add up to at most `M`. Their depths are at least 2
and add up to at most `D`. -/
structure Fits (M D : ℕ) : Prop where
  size : Γ.κ + Γ.π + Γ.r + Γ.v + Γ.w₀ + Γ.w₁ ≤ M
  e₀ : 2 ≤ Γ.e₀
  d : 2 ≤ Γ.d
  depth : Γ.e₀ + Γ.d ≤ D

/-- The pad circuit is an ordinary weak pseudorandom function on `q` uniform points, and the hint problem of the label
circuit is hard. The main theorem uses `HardCircuit` instead, which allows a generalized function. -/
structure Hard (q s : ℕ) (ε : ℝ) : Prop where
  pads : WeakPRF (fun k x => Γ.pad.val x k Γ.d Γ.top) q s ε
  hints : ¬Solved (fun (p : V Γ.r × V Γ.v) i o => Γ.labels.val p.1 p.2 Γ.e₀ (Γ.out i o)) Γ.v₀ s ε

end Circuits

/-- The dimensions of the circuits, the inputs that their wires read at level 0, their output wires and the hidden bit
to be found are computable in polynomial time. The gates need not be. -/
structure UCircuits {α : Type} (e : α → Unif.Tree) {R : ℕ} (Γ : α → Circuits R) : Prop where
  κ : PTime e fun a => (Γ a).κ
  π : PTime e fun a => (Γ a).π
  r : PTime e fun a => (Γ a).r
  v : PTime e fun a => (Γ a).v
  w₀ : PTime e fun a => (Γ a).w₀
  w₁ : PTime e fun a => (Γ a).w₁
  e₀ : PTime e fun a => (Γ a).e₀
  d : PTime e fun a => (Γ a).d
  labels : PTime e fun a => (Γ a).labels.inp
  out : PTime e fun a => (Γ a).out
  v₀ : PTime e fun a => (Γ a).v₀
  pad : PTime e fun a => (Γ a).pad.inp
  top : PTime e fun a => (Γ a).top

/-- The dimensions stay computable after a change of parameter that is computable in polynomial time. -/
theorem UCircuits.pull {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {R : ℕ} {Γ : α → Circuits R}
    (h : UCircuits e Γ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UCircuits e' fun a => Γ (φ a) :=
  ⟨h.κ.pull φ hφ, h.π.pull φ hφ, h.r.pull φ hφ, h.v.pull φ hφ, h.w₀.pull φ hφ, h.w₁.pull φ hφ, h.e₀.pull φ hφ,
    h.d.pull φ hφ, h.labels.pull φ hφ, h.out.pull φ hφ, h.v₀.pull φ hφ, h.pad.pull φ hφ, h.top.pull φ hφ⟩

end Pke.IndependentFactors.Pass

namespace Pke.BiasedNoise

open Pke.Keys

variable {κ π q q' s s' : ℕ} {ε ε' : ℝ} {f : V κ → V π → F2}

/-- A weak pseudorandom function stays one for fewer points, smaller distinguishers and a larger advantage. -/
theorem WeakPRF.mono (h : WeakPRF f q s ε) (hq : q' ≤ q) (hs : s' ≤ s) (hε : ε ≤ ε') : WeakPRF f q' s' ε' := by
  have inj := Fin.castLE_injective hq
  have cut := Pseudorandom.map_proj h (f := fun y : (Fin q → V π) × V q => (fun i => y.1 (Fin.castLE hq i),
    fun i => y.2 (Fin.castLE hq i))) (by fun_prop)
    (law_pair_unif (X := fun (x : Fin q → V π) i => x (Fin.castLE hq i)) (law_restrict inj) fun _ => law_restrict inj)
  refine Indist.mono ?_ hs hε
  rw [← law_comp (law_pair_unif law_id fun _ => law_restrict (Ω := V π) inj)]
  exact cut

end Pke.BiasedNoise
